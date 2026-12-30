// Checks the ranking of the search on the index of a built site: node site/test_search.js SITE_DIR
"use strict";
const fs = require("fs");
const path = require("path");
const { prepare, search } = require("./search.js");

const read = name => JSON.parse(fs.readFileSync(path.join(process.argv[2], "search", name + ".json"), "utf8"));
const groups = prepare(read("pages"), read("decls"));

// [query, group, a title that must be among the first `n` hits of the group, n, the group must come first]
const CASES = [
  ["fista_rate", "declarations", /^fista_rate$/, 1, true],
  ["ConvexAnalysis.fista_rate", "declarations", /^fista_rate$/, 1, false],
  ["BC 5.5", "books", /^BC Theorem 5\.5$/, 1, true],
  ["bc 13.37", "books", /^BC \w+ 13\.37$/, 1, true],
  ["Beck 10.34", "books", /^Beck \w+ 10\.34$/, 1, true],
  ["fenchel moreau", "declarations", /fenchelConjugate_fenchelConjugate/, 10, false],
  ["Fenchel–Moreau", "declarations", /fenchelConjugate_fenchelConjugate/, 10, false],
  ["proximal gradient strongly convex", "declarations", /strong|fista|proxGrad|ista/i, 10, false],
  ["KKT", "declarations", /KKT/, 10, false],
  ["newton kantorovich", "declarations", /^newton_kantorovich/, 3, false],
];
let failed = 0;
for (const [query, key, title, n, first] of CASES) {
  const found = search(groups, query);
  const group = found.find(g => g.key === key);
  const top = group ? group.hits.slice(0, n).map(h => h.title) : [];
  const ok = top.some(t => title.test(t)) && (!first || found[0].key === key);
  if (!ok) failed++;
  if (!ok || process.env.VERBOSE) {
    console.log(`${ok ? "ok  " : "FAIL"} ${query}: ` + found.map(g => `${g.key} ${g.hits.length}: ` +
      g.hits.slice(0, 5).map(h => h.title).join(", ")).join(" | "));
  }
}
if (search(groups, "qqqzzz").length) { failed++; console.log("FAIL a word that occurs nowhere has results"); }
console.log(`search: ${CASES.length + 1} queries, ${failed} failed`);
process.exit(failed ? 1 : 0);
