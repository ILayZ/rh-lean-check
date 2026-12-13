"""Golf pass 1: shorten `Ns.name` to `name` by adding a file-level `open Ns`.
usage: golf_open.py EDITABLE_LIST SRC_DIR OUT_DIR
Writes changed files (relative paths) into OUT_DIR. Only single-segment namespaces
followed by a lowercase name (Ideal.span, not Ideal.Quotient.mk) are touched.
`open` at file level does not leak to importers, so any breakage is local to the file."""
import re, sys, os, collections
edlist, src, out = sys.argv[1:4]
mods = [l.strip() for l in open(edlist) if l.strip()]
QUAL = re.compile(r"(?<![\w.'@])([A-Z][A-Za-z0-9_']{2,})\.([a-z_][A-Za-z0-9_'!?₀-₉]*)(?![\w'.])")
DECL = re.compile(r"\b(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|namespace|section|end|open|export)\s+$")
BINDER = lambda P: re.compile(r"(?:[({⦃\[]|fun|∀|∃|λ)\s*(?:[\w'\s]*\s)?" + re.escape(P) + r"\b")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+")
SKIPNAMES = {"mk", "ext", "induction", "rec", "casesOn", "recOn", "lift", "out", "ind"}
def mask(s):
    # blank out comments and strings, keep length
    res = list(s); i = 0; n = len(s); depth = 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i); j = n if j < 0 else j
            for k in range(i, j): res[k] = " "
            i = j; continue
        if s.startswith("/-", i):
            depth += 1; res[i] = res[i+1] = " "; i += 2; continue
        if depth and s.startswith("-/", i):
            depth -= 1; res[i] = res[i+1] = " "; i += 2; continue
        if depth:
            if s[i] != "\n": res[i] = " "
            i += 1; continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            for k in range(i, min(j + 1, n)):
                if s[k] != "\n": res[k] = " "
            i = j + 1; continue
        i += 1
    return "".join(res)
changed = 0; saved = 0
for m in mods:
    rel = m.replace(".", "/") + ".lean"
    p = os.path.join(src, rel)
    if not os.path.exists(p): continue
    s = open(p, encoding="utf-8").read()
    ms = mask(s)
    if re.search(r"^\s*namespace\b", ms, re.M):
        pass
    hits = collections.defaultdict(list)
    for mt in QUAL.finditer(ms):
        P, nm = mt.group(1), mt.group(2)
        if nm in SKIPNAMES: continue
        if DECL.search(ms[max(0, mt.start()-40):mt.start()]): continue
        hits[P].append(mt)
    opens = [P for P, L in hits.items() if 2 * len(L) > 1 and not BINDER(P).search(ms)]
    # names introduced unqualified by several namespaces are ambiguous: drop the minority namespace
    owner = collections.defaultdict(set)
    for P in opens:
        for mt in hits[P]: owner[mt.group(2)].add(P)
    bad_names = {nm for nm, Ps in owner.items() if len(Ps) > 1}
    # also avoid names that already appear unqualified in the file (could be a different constant)
    sel = []
    for P in opens:
        good = [mt for mt in hits[P] if mt.group(2) not in bad_names
                and not re.search(r"(?<![\w.'])" + re.escape(mt.group(2)) + r"(?![\w'])", ms.replace(P + "." + mt.group(2), ""))]
        if 2 * len(good) > 1: sel.append((P, good))
    if not sel: continue
    edits = sorted([(mt.start(), mt.start() + len(P) + 1) for P, L in sel for mt in L])
    t = s
    for a, b in reversed(edits): t = t[:a] + t[b:]
    # insert `open ...` after the import block
    lines = t.split("\n"); k = 0
    for i, l in enumerate(lines):
        if IMPORT.match(l): k = i + 1
    lines.insert(k, "open " + " ".join(sorted(P for P, _ in sel)))
    t = "\n".join(lines)
    saved += 2 * len(edits) - 1 - len(sel)
    os.makedirs(os.path.dirname(os.path.join(out, rel)), exist_ok=True)
    open(os.path.join(out, rel), "w", encoding="utf-8").write(t)
    changed += 1
print(f"golf_open: files changed {changed}, est. tokens saved {saved}")
