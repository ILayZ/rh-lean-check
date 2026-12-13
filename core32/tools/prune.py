"""Delete declarations unreachable from absMain from editable files.
usage: prune.py prune_report.json SRC_DIR OUT_DIR"""
import json, sys, os, re
rep = json.load(open(sys.argv[1])); src = sys.argv[2]; out = sys.argv[3]
by = {}
for d in rep["decls"]:
    by.setdefault(d["m"], []).append(d)
def path(m): return os.path.join(src, *m.split(".")) + ".lean"
def u16_to_idx(line, col):
    # convert utf16 column to python str index
    n = 0; i = 0
    while i < len(line) and n < col:
        n += 2 if ord(line[i]) > 0xFFFF else 1; i += 1
    return i
removed = 0
for m in rep["editable"]:
    ds = by.get(m, [])
    if not ds: continue
    # group ranges; a range is kept if any decl inside it (or equal) is kept
    rngs = {}
    for d in ds:
        k = (d["sl"], d["sc"], d["el"], d["ec"]); rngs.setdefault(k, []).append(d["keep"])
    keys = sorted(rngs)
    keep = {k: any(v) for k, v in rngs.items()}
    # propagate: an outer range containing a kept inner range is kept
    def inside(a, b): return (b[0], b[1]) <= (a[0], a[1]) and (a[2], a[3]) <= (b[2], b[3])
    for a in keys:
        if keep[a]:
            for b in keys:
                if b != a and inside(a, b): keep[b] = True
    dels = [k for k in keys if not keep[k] and not any(b != k and inside(k, b) and not keep[b] for b in keys)]
    if not dels: continue
    lines = open(path(m), encoding="utf-8").read().split("\n")
    for (sl, sc, el, ec) in sorted(dels, reverse=True):
        a = lines[sl-1]; b = lines[el-1]
        ai = u16_to_idx(a, sc); bi = u16_to_idx(b, ec)
        new = a[:ai] + b[bi:]
        lines[sl-1:el] = [new] if new.strip() else []
        removed += 1
    op = os.path.join(out, *m.split(".")) + ".lean"
    os.makedirs(os.path.dirname(op), exist_ok=True)
    open(op, "w", encoding="utf-8").write("\n".join(lines))
print("removed", removed, "declarations")
