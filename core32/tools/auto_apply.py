"""Rewrite theorem bodies to the closing tactic TryAuto found, when that is shorter.
usage: auto_apply.py SRC_DIR OUT_DIR auto_*.json"""
import json, sys, os, re, glob, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
import pr_lightweight_checks as p
src, out = sys.argv[1], sys.argv[2]
ents = []
for f in sys.argv[3:]: ents += json.load(open(f))
by = collections.defaultdict(list)
for e in ents: by[e["m"]].append(e)
def cp_col(line, u16):
    """utf16 column -> python code point column"""
    n = 0
    for i, ch in enumerate(line):
        if n >= u16: return i
        n += 2 if ord(ch) > 0xFFFF else 1
    return len(line)
def body_start(t):
    """index just after the first depth-0 ':=' of a declaration text, or None"""
    depth = 0; i = 0; n = len(t)
    while i < n:
        ch = t[i]
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j < 0 else j; continue
        if t.startswith("/-", i):
            j = t.find("-/", i); i = n if j < 0 else j + 2; continue
        if ch in "([{⟨⦃": depth += 1
        elif ch in ")]}⟩⦄": depth -= 1
        elif depth == 0 and t.startswith(":=", i): return i + 2
        i += 1
    return None
total_saved = 0; files = 0; applied = 0
for m, L in by.items():
    rel = m.replace(".", "/") + ".lean"
    path = os.path.join(src, rel)
    if not os.path.exists(path): continue
    lines = open(path, encoding="utf-8").read().split("\n")
    # absolute offsets of line starts
    starts = [0]
    for l in lines: starts.append(starts[-1] + len(l) + 1)
    text = "\n".join(lines)
    edits = []
    for e in sorted(L, key=lambda e: -e["sl"]):
        a = starts[e["sl"] - 1] + cp_col(lines[e["sl"] - 1], e["sc"]); b = starts[e["el"] - 1] + cp_col(lines[e["el"] - 1], e["ec"])
        decl = text[a:b]
        if re.search(r"\b(where|termination_by|decreasing_by|mutual)\b", decl): continue
        k = body_start(decl)
        if k is None: continue
        body = decl[k:]
        new = " by " + e["tac"]
        if p.count_normalized_tokens(body) <= p.count_normalized_tokens(new): continue
        if any(not (b2 <= a or a2 >= b) for a2, b2, _ in edits): continue
        edits.append((a + k, b, new))
    if not edits: continue
    before = p.count_normalized_tokens(text)
    for a, b, new in sorted(edits, reverse=True): text = text[:a] + new + text[b:]
    total_saved += before - p.count_normalized_tokens(text); files += 1; applied += len(edits)
    os.makedirs(os.path.dirname(os.path.join(out, rel)), exist_ok=True)
    open(os.path.join(out, rel), "w", encoding="utf-8").write(text)
print(f"auto_apply: entries {len(ents)}, applied {applied} in {files} files, tokens saved {total_saved}")
