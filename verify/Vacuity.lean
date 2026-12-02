import ConvexAnalysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Core
import Aesop

/-!
# A scan for vacuous statements

Lean's kernel checks proofs, not whether a statement says something. A theorem whose hypotheses can
never hold together is proved vacuously, and a theorem about a predicate that holds for all
arguments (or for none) says less than it seems to. This metaprogram looks for both, with cheap
automation under a heartbeat limit.

* **Theorems.** For every theorem of every `ConvexAnalysis` module, private ones included (and the
  lemmas Lean generates for them, such as `eq_def` and `injEq`), all leading `∀` and `→` of the
  statement are introduced as local assumptions (`forallTelescope`), so premises of the conclusion
  count as hypotheses, and the scan tries to prove `False` from them, with a `positivity` check (a
  hypothesis `a < 0`, `a ≤ 0` or `a = 0` refuted by `positivity`), `contradiction`, `linarith`,
  `omega`, `nlinarith`, `simp_all`, `simp_all` followed by `linarith`, and a bounded `aesop`.
  Theorems whose conclusion is `False` (after the telescope) are skipped: their hypotheses are
  meant to be contradictory. A conclusion `¬ P`, `a ≠ b` or `a ∉ s` is not opened, so the
  hypotheses of such a theorem are scanned like any other.
* **Predicates.** For every `Prop`-valued definition or inductive predicate of the library, the scan
  tries to prove `P args` and `¬ P args` for arbitrary arguments, with `simp_all`, `linarith`
  after `simp_all`, `constructor`, `cases` and a bounded `aesop`. Definitions are unfolded;
  structures are split by `constructor` and `cases`.
* **Sets.** For every `Set`-valued definition of the library, the scan tries to prove that it is
  `univ` or `∅` for arbitrary arguments, with the same tactics.

Each success is a *hit*. The scan fails unless every hit is on `allowList` with a reason, and it
fails on an entry of `allowList` that is no longer a hit (in a full scan).

This is a heuristic. A hit is a proof that the hypotheses are inconsistent (or that the predicate is
trivial), so there are no false hits, but a hit can be intended. The absence of hits does not prove
consistency: the automation finds only contradictions that these tactics see.
`verify/NonVacuity.lean` complements it with objects that satisfy the hypotheses of the main
theorems. Canaries at the end of this file check that each kind of check still finds what it
should.

Usage: `lake env lean verify/Vacuity.lean`. Set `VACUITY_MODULES` to a comma-separated list of
module names to scan only these; an unknown name is an error.
-/

open Lean Meta Elab Term Tactic Command

namespace VacuityScan

/-- Heartbeat budget, in thousands as for `maxHeartbeats`, for one tactic on one goal. -/
def budget : Nat := 2000

/-- Hits that are intended, with the reason. -/
def allowList : List (Name × String) := []

/-- Is the conclusion `False`? Such theorems derive a contradiction from their hypotheses on
purpose. -/
def isFalse (e : Expr) : MetaM Bool :=
  return (← whnfR e).isFalse

/-- Is the conclusion a negation, `a ≠ b` or `a ∉ s` (`whnfR` unfolds `≠` to `¬`)?
`forallTelescope` does not open it, so its hypotheses are the theorem's own, which should be
consistent as for any other theorem. -/
def isNegation (e : Expr) : MetaM Bool :=
  return (← whnfR e).isAppOf ``Not

/-- Runs `x` under the heartbeat budget, catching every exception, and undoes its effects on the
state; `true` if `x` returns `true`. -/
def bounded (x : TermElabM Bool) : TermElabM Bool := do
  let s ← saveState
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
      withCurrHeartbeats <| Term.withoutErrToSorry x)
    (fun _ => pure false)
  s.restore (restoreInfo := true)
  return r

/-- Is `goal` assigned a closed proof without `sorry`? -/
def isClosed (goal : MVarId) : TermElabM Bool := do
  let pf ← instantiateMVars (mkMVar goal)
  return !pf.hasSorry && !pf.hasExprMVar

/-- Runs `tac` on `goal` under the heartbeat budget; `true` if it closes the goal. -/
def closes (goal : MVarId) (tac : TSyntax `tactic) : TermElabM Bool := bounded do
  let gs ← Tactic.run goal (evalTactic tac)
  return gs.isEmpty && (← isClosed goal)

/-- Is `e` a numeral `0`? -/
def isZero (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit? == some 0 || n.nat? == some 0
  | (``Zero.zero, #[_, _]) => true
  | _ => false

/-- Closes the goal `False` from a hypothesis `a < 0`, `a ≤ 0` or `a = 0` that `positivity`
refutes. -/
def positivityRefutes (goal : MVarId) : TermElabM Bool := goal.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    let h := d.toExpr
    let some (rel, a, zero, strict) := (match t.getAppFnArgs with
      | (``LT.lt, #[_, _, a, b]) => if isZero b then some (0, a, b, false) else none
      | (``LE.le, #[_, _, a, b]) => if isZero b then some (1, a, b, true) else none
      | (``Eq, #[_, a, b]) => if isZero b then some (2, a, b, true) else none
      | _ => none : Option (Nat × Expr × Expr × Bool)) | continue
    let ok ← bounded do
      let p ← mkFreshExprMVar (← mkAppM (if strict then ``LT.lt else ``LE.le) #[zero, a])
      Mathlib.Meta.Positivity.positivity p.mvarId!
      -- `a < 0` and `0 ≤ a`, or `a ≤ 0` and `0 < a`, give `0 < 0`; `a = 0` and `0 < a` give
      -- `a ≠ 0`
      let pf ← match rel with
        | 0 => mkAppM ``lt_irrefl #[a] >>= (mkAppM' · #[← mkAppM ``lt_of_lt_of_le #[h, p]])
        | 1 => mkAppM ``lt_irrefl #[zero] >>= (mkAppM' · #[← mkAppM ``lt_of_lt_of_le #[p, h]])
        | _ => mkAppM ``ne_of_gt #[p] >>= (mkAppM' · #[h])
      unless ← isDefEq (← inferType pf) (mkConst ``False) do return false
      goal.assign pf
      isClosed goal
    if ok then return true
  return false

/-- The tactics tried on a goal `False`, with their names. -/
def theoremTactics : TermElabM (List (String × TSyntax `tactic)) := do
  return [("contradiction", ← `(tactic| contradiction)),
    ("linarith", ← `(tactic| linarith)),
    ("omega", ← `(tactic| omega)),
    ("nlinarith", ← `(tactic| nlinarith)),
    ("simp_all", ← `(tactic| simp_all)),
    ("simp_all; linarith", ← `(tactic| (simp_all <;> linarith))),
    ("aesop", ← `(tactic| aesop (config := { terminal := true, maxRuleApplications := 50 })))]

/-- The tactics tried on a goal that states a predicate, or its negation, for arbitrary
arguments. -/
def predicateTactics : TermElabM (List (String × TSyntax `tactic)) := do
  return [("simp_all", ← `(tactic| simp_all)),
    ("intros; simp_all", ← `(tactic| (intros; simp_all))),
    ("intros; simp_all; linarith", ← `(tactic| (intros; simp_all <;> linarith))),
    ("constructor; simp_all", ← `(tactic| (constructor <;> intros <;> simp_all))),
    ("intro; cases; simp_all", ← `(tactic| (intro h; cases h <;> simp_all))),
    ("intro; cases; linarith", ← `(tactic| (intro h; cases h <;> linarith))),
    ("aesop", ← `(tactic| aesop (config := { terminal := true, maxRuleApplications := 50 })))]

/-- The name of the first tactic that closes the goal `t` in the current context, if any. -/
def tryProve (t : Expr) (tacs : List (String × TSyntax `tactic)) (withPositivity := false) :
    TermElabM (Option String) := do
  let goal := (← mkFreshExprMVar t).mvarId!
  if withPositivity then
    if ← positivityRefutes goal then return some "positivity"
  for (tn, tac) in tacs do
    if ← closes goal tac then return some tn
  return none

/-- Is `c` not an internal declaration (auxiliary proofs, matchers)? Generated lemmas such as
`eq_def` and `injEq` pass this test. -/
def isUserDecl (c : Name) : Bool :=
  !(privateToUserName c).isInternalDetail

/-- What the scan did with a declaration. -/
inductive Kind where
  /-- A theorem with at least one hypothesis whose conclusion is not `False`. -/
  | thm
  /-- A theorem without hypotheses, or with the conclusion `False`. -/
  | skipped
  /-- A `Prop`-valued definition or inductive predicate. -/
  | pred
  /-- A `Set`-valued definition. -/
  | set
  /-- Anything else. -/
  | other
  deriving BEq

/-- Scans the declaration `c`: its kind, and a description of the hit if there is one. -/
def scanConst (c : Name) (thmTacs predTacs : List (String × TSyntax `tactic)) :
    TermElabM (Kind × Option String) := do
  let some ci := (← getEnv).find? c | return (.other, none)
  match ci with
  | .thmInfo info =>
    forallTelescope info.type fun xs concl => do
      if xs.isEmpty || (← isFalse concl) then return (.skipped, none)
      let neg := if ← isNegation concl then ", conclusion a negation" else ""
      let r ← tryProve (mkConst ``False) thmTacs (withPositivity := true)
      return (.thm, r.map (s!"hypotheses inconsistent ({·}{neg})"))
  | .defnInfo _ | .inductInfo _ =>
    if isClass (← getEnv) c then return (.other, none)
    forallTelescope ci.type fun xs res => do
      let p := mkAppN (mkConst c (ci.levelParams.map mkLevelParam)) xs
      if res.isProp then
        let body ← deltaExpand p (· == c)
        if let some tn ← tryProve body predTacs then
          return (.pred, some s!"predicate always true ({tn})")
        if let some tn ← tryProve (mkNot body) predTacs then
          return (.pred, some s!"predicate always false ({tn})")
        return (.pred, none)
      if res.isAppOfArity ``Set 1 then
        let body ← deltaExpand p (· == c)
        let r ← withLocalDeclD `a res.appArg! fun a => do
          let mem ← mkAppM ``Membership.mem #[body, a]
          if let some tn ← tryProve mem predTacs then
            return some s!"set always univ ({tn})"
          if let some tn ← tryProve (mkNot mem) predTacs then
            return some s!"set always empty ({tn})"
          return (none : Option String)
        return (.set, r)
      return (.other, none)
  | _ => return (.other, none)

/-! Canaries: the scan must find these, or it has stopped working. -/

/-- A canary: inconsistent hypotheses. -/
theorem canary_linarith (L : ℝ) (hL : 0 < L) (hL' : 2 * L ≤ L) : L = 1 := by linarith

/-- A canary: inconsistent hypotheses, found by `positivity`. -/
theorem canary_positivity {E : Type*} [NormedAddCommGroup E] (x : E) (h : ‖x‖ + 1 ≤ 0) :
    x = 0 := by
  linarith [norm_nonneg x]

/-- A canary: inconsistent hypotheses, found by `nlinarith`. -/
theorem canary_nlinarith (x y : ℝ) (hx : 1 < x) (hy : 1 < y) (h : x * y < 1) : x = y := by
  nlinarith

/-- A canary: inconsistent hypotheses, found by `contradiction`. -/
theorem canary_contradiction (x : ℝ) (h : x ≠ x) : x = 1 := absurd rfl h

/-- A canary: inconsistent hypotheses, found by `omega`. -/
theorem canary_omega (m n : ℕ) (h : 2 * n + 1 = 2 * m) : m = n := by omega

/-- A canary: inconsistent hypotheses, found by `positivity` from `a = 0`. -/
theorem canary_positivity_eq (x : ℝ) (h : x ^ 2 + 1 = 0) : x = 0 := by nlinarith

/-- A canary: a structure that always holds. -/
structure CanaryStructTrue (f : ℝ → ℝ) : Prop where
  /-- A trivial field. -/
  le : ∀ x, f x ≤ f x

/-- A canary: a structure that never holds. -/
structure CanaryStructFalse (L : ℝ) : Prop where
  /-- A field. -/
  pos : 0 < L
  /-- A field that contradicts `pos`. -/
  neg : L < 0

/-- A canary: a predicate that never holds, for a numeric reason. -/
def CanaryNumeric (L : ℝ) : Prop := 0 < L ∧ 2 * L ≤ L

/-- A canary: a set that is always `univ`. -/
def canaryUniv (f : ℝ → ℝ) : Set ℝ := {x | f x ≤ f x}

/-- A canary: a predicate that always holds. -/
def CanaryTrue (f : ℝ → ℝ) : Prop := ∀ x, f x ≤ f x ∨ x ∈ (∅ : Set ℝ)

/-- A canary: a predicate that never holds. -/
def CanaryFalse (f : ℝ → ℝ) : Prop := ∃ x, f x < f x

/-- A canary: a set that is always empty. -/
def canaryEmpty (f : ℝ → ℝ) : Set ℝ := {x | f x ≠ f x}

end VacuityScan

-- The heartbeat limit applies to each tactic call (`budget`), not to the whole scan.
set_option maxHeartbeats 0 in
open VacuityScan in
run_cmd liftTermElabM do
  let env ← getEnv
  let only := (← IO.getEnv "VACUITY_MODULES").map fun s ↦
    (s.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  if let some ms := only then
    for m in ms do
      unless env.header.moduleNames.contains m.toName do
        throwError m!"VACUITY_MODULES: unknown module {m}"
  let thmTacs ← theoremTactics
  let predTacs ← predicateTactics
  -- each canary, with the check that must find it
  for (c, tn) in [(``canary_contradiction, "inconsistent (contradiction"),
      (``canary_linarith, "inconsistent (linarith"), (``canary_omega, "inconsistent (omega"),
      (``canary_nlinarith, "inconsistent (nlinarith"),
      (``canary_positivity, "inconsistent (positivity"),
      (``canary_positivity_eq, "inconsistent (positivity"), (``CanaryTrue, "always true"),
      (``CanaryFalse, "always false"), (``CanaryStructTrue, "always true"),
      (``CanaryStructFalse, "always false"), (``CanaryNumeric, "always false"),
      (``canaryEmpty, "always empty"), (``canaryUniv, "always univ")] do
    let some msg := (← scanConst c thmTacs predTacs).2 |
      throwError m!"the scan misses the canary {c}"
    unless (msg.splitOn tn).length > 1 do
      throwError m!"the canary {c} is found, but not as expected: {msg}"
  let t0 ← IO.monoMsNow
  let mut counts : Array (Kind × Nat) := #[(.thm, 0), (.skipped, 0), (.pred, 0), (.set, 0)]
  let mut hits : Array (Name × String) := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mod.getRoot == `ConvexAnalysis do continue
    if let some ms := only then
      unless ms.contains mod.toString do continue
    let t1 ← IO.monoMsNow
    for c in data.constNames do
      unless isUserDecl c do continue
      let (k, hit?) ← scanConst c thmTacs predTacs
      counts := counts.map fun (k', n) => (k', if k == k' then n + 1 else n)
      if let some msg := hit? then hits := hits.push (c, msg)
    if only.isSome then
      logInfo m!"{mod}: {(← IO.monoMsNow) - t1} ms"
  let allowed := allowList.map (·.1)
  let bad := hits.filter (·.1 ∉ allowed)
  let stale := if only.isSome then [] else allowed.filter (· ∉ hits.map (·.1))
  let fmt (h : Name × String) : MessageData := m!"{h.1}: {h.2}"
  let n (k : Kind) : Nat := ((counts.find? (·.1 == k)).map (·.2)).getD 0
  if n .thm == 0 then
    throwError "no theorems found in `ConvexAnalysis` modules"
  logInfo m!"scanned {n .thm} theorems ({n .skipped} more without hypotheses or with conclusion \
    `False` skipped), {n .pred} predicates and {n .set} set-valued definitions in \
    {(← IO.monoMsNow) - t0} ms; {hits.size} hits, {hits.size - bad.size} of them allowed\n\
    {MessageData.joinSep (hits.toList.map fmt) "\n"}"
  unless bad.isEmpty do
    throwError m!"hits not on the allow-list:\n{MessageData.joinSep (bad.toList.map fmt) "\n"}"
  unless stale.isEmpty do
    throwError m!"allow-list entries that are no longer hits: {stale}"
