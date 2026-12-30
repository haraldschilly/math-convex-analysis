// The search of the website. `site/search.py` writes the index; `site/test_search.js` checks the ranking.
(() => {
  "use strict";

  // lower case without accents; dashes separate words
  const norm = text => text.normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase()
    .replace(/[\u2010-\u2015\-]+/g, " ");
  // the words of a Lean name: `isKKTPoint` is `is`, `kkt`, `point`
  const parts = name => norm(name.replace(/([a-z0-9])([A-Z])/g, "$1 $2").replace(/([A-Z]+)([A-Z][a-z])/g, "$1 $2"))
    .split(/[^a-z0-9']+/).filter(Boolean);
  const words = text => norm(text).split(/[^a-z0-9.']+/).map(w => w.replace(/^\.+|\.+$/g, "")).filter(Boolean);
  const squash = text => norm(text).replace(/[^a-z0-9]+/g, "");
  const isNumber = word => /^([0-9]+|[ivxlc]+)(\.[0-9]+)+$/.test(word);
  const stem = word => word.length > 5 ? word.replace(/(ly|ity|s)$/, "") : word;

  // the query: words, and the Lean names among them, which are matched as a whole
  function parse(query) {
    const list = [];
    const text = query.replace(/\bConvexAnalysis\./g, "");
    for (const raw of text.trim().split(/\s+/)) {
      if (/[_]|[a-z][A-Z]|[A-Za-z]\.[A-Za-z]/.test(raw)) list.push({ name: squash(raw), word: norm(raw) });
      else for (const word of words(raw)) list.push({ word, stem: stem(word), number: isNumber(word) });
    }
    const all = words(text);
    return { list, squashed: squash(text), pairs: all.slice(1).map((w, i) => all[i] + " " + w) };
  }

  // how well one word of the query fits an item; 0 if not at all
  function fit(q, item) {
    if (q.name !== undefined) return item.squashed.includes(q.name) ? 12 : item.text.includes(q.word) ? 4 : 0;
    if (q.number) return item.label.includes(q.word) ? 20 : (" " + item.text + " ").includes(" " + q.word + " ") ? 8 : 0;
    let best = 0;
    for (const t of item.tokens) {
      if (t === q.word) return 10;
      if (t.startsWith(q.stem)) best = Math.max(best, 7);
      else if (t.length >= 4 && q.word.startsWith(t)) best = Math.max(best, 5);
    }
    if (best) return best;
    if (q.stem.length >= 4 && item.squashed.includes(q.stem)) return 5;
    const has = list => list.some(t => q.stem.length < 3 ? t === q.word : t.startsWith(q.stem));
    return has(item.body) ? 4 : has(item.context) ? 2 : 0;
  }

  function score(q, item) {
    let total = 0;
    for (const word of q.list) {
      const s = fit(word, item);
      if (!s) return 0;
      total += s;
    }
    if (item.squashed === q.squashed) total += 100;
    else if (item.last === q.squashed) total += 60;
    else if (q.squashed.length > 4 && item.squashed.includes(q.squashed)) total += 15;
    for (const pair of q.pairs) if (item.text.includes(pair)) total += 6;
    return total + item.weight;
  }

  // an item: `name` is what counts most, `body` its description, `context` what is around it
  function item(name, body, context, more) {
    return Object.assign({
      squashed: squash(name), last: squash(name.split(".").pop()), tokens: parts(name), body: words(body),
      context: words(context), text: words(name + " " + body).join(" "), label: [], weight: 0,
    }, more);
  }

  function prepare(front, rest) {
    const groups = {
      pages: front.pages.map(([url, title, page]) => item(title, "", page, {
        url, title, note: page,
        weight: (page ? 0 : 3) - (/^(roadmap|design|contents|checks)\./.test(url) ? 4 : 0),
      })),
      books: front.books.map(([url, label, authors, names]) =>
        item(label, authors, names, { url, title: label, note: names, label: words(label) })),
      findings: front.findings.map(([url, title, text]) =>
        item(title, text, "", { url, title, note: text, label: words(title) })),
      declarations: [],
    };
    if (rest) {
      const context = rest.modules.map(([module, title, about]) => `${title} ${about} ${parts(module).join(" ")}`);
      groups.declarations = rest.decls.map(([name, module, def, text]) => {
        const api = front.docs + "docs/ConvexAnalysis/" + rest.modules[module][0].replace(/\./g, "/") + ".html#" +
          "ConvexAnalysis." + name;
        return item(name, text, context[module], {
          url: api, title: name, note: text, map: front.map + "leanviz/#/d/ConvexAnalysis." + name,
          // the shorter name is usually the main statement
          weight: (def ? 0 : 1) - name.length / 100,
        });
      });
    }
    return groups;
  }

  const TITLES = { pages: "Pages", books: "Results of books and papers", findings: "Findings",
    declarations: "Lean declarations" };

  // the groups with hits, the best first; each `{key, title, hits}` with the hits sorted
  function search(groups, query) {
    const q = parse(query);
    if (!q.list.length) return [];
    const numbered = q.list.some(w => w.number), lean = q.list.some(w => w.name !== undefined);
    return Object.keys(TITLES).map((key, order) => {
      const hits = groups[key].map(it => [score(q, it), it]).filter(([s]) => s > 0).sort((a, b) => b[0] - a[0]);
      let rank = hits.length ? hits[0][0] : 0;
      if (key === "books" && numbered) rank += 1000;
      if (key === "declarations" && lean) rank += 1000;
      return { key, order, title: TITLES[key], rank, hits: hits.map(([, it]) => it) };
    }).filter(g => g.hits.length).sort((a, b) => b.rank - a.rank || a.order - b.order);
  }

  if (typeof module !== "undefined") {
    module.exports = { prepare, search };
    return;
  }

  const input = document.getElementById("q");
  const status = document.getElementById("search-status");
  const results = document.getElementById("search-results");
  const SHOWN = { pages: 6, books: 8, findings: 6, declarations: 30 };
  let groups = null, loading = null;

  const get = url => fetch(url).then(r => {
    if (!r.ok) throw new Error(r.status);
    return r.json();
  });
  function load() {
    loading ??= (async () => {
      const [front, rest] = await Promise.all([get("search/pages.json"), get("search/decls.json")]);
      groups = prepare(front, rest);
    })().catch(error => {
      loading = null;
      status.textContent = "The index could not be loaded (" + error.message + "). Try again.";
      throw error;
    });
    return loading;
  }

  const element = (tag, text, attributes = {}) => {
    const out = document.createElement(tag);
    if (text) out.textContent = text;
    for (const [k, v] of Object.entries(attributes)) out.setAttribute(k, v);
    return out;
  };

  function row(hit) {
    const li = element("li");
    li.append(element("a", hit.title, { href: hit.url || "./", class: "hit" }));
    if (hit.map) li.append(" ", element("a", "map", { href: hit.map, class: "map-link",
      "aria-label": "Declaration map of " + hit.title }));
    if (hit.note) li.append(element("div", hit.note.length > 260 ? hit.note.slice(0, 260) + " …" : hit.note,
      { class: "note" }));
    return li;
  }

  function show(group) {
    const section = element("section");
    section.append(element("h2", `${group.title} (${group.hits.length})`));
    const list = element("ul", "", { class: "hits" });
    list.append(...group.hits.slice(0, SHOWN[group.key]).map(row));
    section.append(list);
    let shown = SHOWN[group.key];
    if (group.hits.length > shown) {
      const more = element("button", "Show more", { type: "button" });
      more.addEventListener("click", () => {
        const next = group.hits.slice(shown, shown += 100).map(row);
        list.append(...next);
        next[0].querySelector("a").focus();
        more.hidden = shown >= group.hits.length;
      });
      section.append(more);
    }
    return section;
  }

  async function run() {
    const query = input.value;
    history.replaceState(null, "", query ? "?q=" + encodeURIComponent(query) : location.pathname);
    if (!query.trim()) {
      results.replaceChildren();
      status.textContent = "";
      return;
    }
    if (!groups) {
      status.textContent = "Loading the index …";
      await load();
    }
    if (query !== input.value) return;
    const found = search(groups, query);
    const total = found.reduce((n, g) => n + g.hits.length, 0);
    results.replaceChildren(...found.map(show));
    status.textContent = total ? `${total} result${total === 1 ? "" : "s"}` : "No results. Try fewer words.";
  }

  let timer = 0;
  input.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(run, 150);
  });
  input.form.addEventListener("submit", event => {
    event.preventDefault();
    run();
  });
  // arrow keys move between the field and the results
  document.addEventListener("keydown", event => {
    if (event.key !== "ArrowDown" && event.key !== "ArrowUp") return;
    const links = [input, ...results.querySelectorAll("a.hit")];
    const at = links.indexOf(document.activeElement);
    if (at < 0) return;
    const next = links[at + (event.key === "ArrowDown" ? 1 : -1)];
    if (next) {
      event.preventDefault();
      next.focus();
    }
  });
  window.addEventListener("popstate", () => {
    input.value = new URLSearchParams(location.search).get("q") ?? "";
    run();
  });
  input.value = new URLSearchParams(location.search).get("q") ?? "";
  input.focus();
  if (input.value) run();
})();
