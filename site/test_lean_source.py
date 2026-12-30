#!/usr/bin/env python3
"""Tests of the reading of the sources (`site/lean_source.py`) and of the conversion of pages (`site/render.py`).

    lake env lean tools/Docstrings.lean > docstrings.json
    python3 site/test_lean_source.py docstrings.json
"""

import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_source as ls  # noqa: E402
import mathml  # noqa: E402
import render  # noqa: E402

SOURCE = '''
module

/-! # Test: `theorem notThis : True := trivial` -/

@[expose] public section

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Docstring with `:=` and /- a nested comment -/ -/
@[simp, to_additive (attr := simp)]
theorem plain (x : H) (h : x = 0) : x + x = 0 := by
  simp [h]

protected theorem Set.lets (n : ℕ := 1) : let m := n + 1; -- a comment with :=
    have k := m; k = n + 1 := rfl

section Inner
variable (y : H)

omit [InnerProductSpace ℝ H] in
theorem short : y = y := rfl

noncomputable def made (f : ℕ → ℕ) : Foo where
  val := f

def cases : ℕ → ℕ
  | 0 => 0
  | n + 1 => n

structure Box (n : ℕ) where
  /-- The lower corner. -/
  lo : Fin n → ℝ
  hi : Fin n → ℝ

end Inner

theorem _root_.Other.thing {s : Set ℕ} : {x | x ∈ s} = s := rfl

end ConvexAnalysis
'''

VARIABLES = "variable {H : Type*} [NormedAddCommGroup H]\n  [InnerProductSpace ℝ H]"
STATEMENTS = {
    "ConvexAnalysis.plain": ("theorem plain (x : H) (h : x = 0) : x + x = 0", [VARIABLES]),
    "ConvexAnalysis.Set.lets": ("protected theorem Set.lets (n : ℕ := 1) : let m := n + 1; -- a comment with :=\n"
                                "    have k := m; k = n + 1", [VARIABLES]),
    "ConvexAnalysis.short": ("theorem short : y = y", [VARIABLES, "variable (y : H)",
                                                       "omit [InnerProductSpace ℝ H] in"]),
    "ConvexAnalysis.made": ("noncomputable def made (f : ℕ → ℕ) : Foo", [VARIABLES, "variable (y : H)"]),
    "ConvexAnalysis.cases": ("def cases : ℕ → ℕ", [VARIABLES, "variable (y : H)"]),
    "ConvexAnalysis.Box": ("structure Box (n : ℕ) where\n  /-- The lower corner. -/\n  lo : Fin n → ℝ\n"
                           "  hi : Fin n → ℝ", [VARIABLES, "variable (y : H)"]),
    "Other.thing": ("theorem _root_.Other.thing {s : Set ℕ} : {x | x ∈ s} = s", [VARIABLES]),
}

# statements of the library: name, how the signature starts and ends
REAL = [
    ("fista_rate", "theorem fista_rate (hf : ConvexOn ℝ univ f)", "/ (2 * t N ^ 2)"),
    ("ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq",
     "theorem ConvexFun.fenchelConjugate_fenchelConjugate_eq (hf : ConvexFun f)",
     "fenchelConjugate (fenchelConjugate f) = f"),
    ("ConvexAnalysis.exists_isNashEquilibrium", "theorem exists_isNashEquilibrium", "IsNashEquilibrium u σ"),
    ("ConvexFun", "def ConvexFun (f : E → EReal) : Prop", "Prop"),
]


def check(condition: bool, message: str) -> None:
    if not condition:
        sys.exit(f"FAIL: {message}")


def fails(call, text: str) -> None:
    try:
        call()
    except (ValueError, mathml.MathError) as e:
        check(text in str(e), f"the error {e} does not mention {text}")
    else:
        sys.exit(f"FAIL: no error that mentions {text}")


def main() -> None:
    found = ls.declarations(SOURCE)
    check(set(found) == set(STATEMENTS), f"declarations found: {sorted(found)}")
    for name, (signature, variables) in STATEMENTS.items():
        check(found[name].signature == signature, f"{name}: {found[name].signature!r}")
        check(found[name].variables == variables, f"{name}: variables {found[name].variables}")

    entries = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    names = ls.Names(entries, ls.library_modules())
    for name, start, end in REAL:
        _, decl = names.statement(name)
        check(decl.signature.startswith(start) and decl.signature.endswith(end), f"{name}: {decl.signature!r}")

    # the statements of all theorems are found, except those the source does not write as a command of its own:
    # constructors and fields (their type is a declaration too), and a few from `add_decl_doc` and unnamed instances
    theorems = [e["name"] for e in entries if e["kind"] == "theorem" and e["name"].rsplit(".", 1)[0]
                not in names.module_of]
    missing = []
    for name in theorems:
        try:
            names.statement(name)
        except ValueError:
            missing.append(name)
    check(len(missing) <= 20, f"{len(missing)} statements not found, such as {missing[:20]}")

    def page(text: str) -> str:
        return render.render(text, names, {"files": 1234}, link=True)

    out = page("# A\n\n$a_1 < b$ and `$x$` and \\$5, {{count: files}} files.\n\n$$\\|x\\|$$\n\n"
               "```lean\ntheorem t : True := trivial\n```\n\n`fista_rate` `ConvexAnalysis.Prox` `unknownName`\n\n"
               "Text\n#44900 is no heading, see $x_{2}$.\n")
    for part in ("<math", 'class="math-display"', "<code>$x$</code>", "$5", "1,234 files", 'class="kn"',
                 "Algorithms.html#ConvexAnalysis.fista_rate", 'href="docs/ConvexAnalysis/Prox.html"',
                 "<code>unknownName</code>", "#44900 is no heading"):
        check(part in out, f"{part} is missing in {out}")
    check(out.count("<h1") == 1, "a second heading")
    fails(lambda: page("$\\arg$"), "unknown command")
    fails(lambda: page("$x^{2$"), "unbalanced")
    fails(lambda: page("costs $ 5"), "without its partner")
    fails(lambda: page("`ConvexAnalysis.noSuchName`"), "noSuchName")
    fails(lambda: page("{{statement: noSuchName}}"), "noSuchName")
    fails(lambda: page("a {{statement: fista_rate}}"), "line of its own")

    print(f"OK: statements from the sources ({len(theorems) - len(missing)} of {len(theorems)} theorems found)")


if __name__ == "__main__":
    main()
