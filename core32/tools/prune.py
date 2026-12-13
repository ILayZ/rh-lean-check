"""Block-based pruning of declarations unreachable from absMain.
usage: prune.py prune_report.json SRC_DIR OUT_DIR"""
import json, sys, os, re
rep = json.load(open(sys.argv[1])); src = sys.argv[2]; out = sys.argv[3]
by = {}
for d in rep["decls"]:
    by.setdefault(d["m"], []).append(d)
def path(root, m): return os.path.join(root, *m.split(".")) + ".lean"
DROP = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(example|#check|#print|#eval|#guard\w*|#reduce|#synth|#lint)\b")
PREFIX = re.compile(r"^(?:open\b.*\bin|set_option\b.*\bin|variable\b.*\bin|@\[[^\]]*\])\s*$")
removed = 0; emptied = 0
for m in rep["editable"]:
    ds = by.get(m, [])
    lines = open(path(src, m), encoding="utf-8").read().split("\n")
    n = len(lines)
    # block starts: column-0, non-blank lines that are not comment continuations
    starts = []
    in_cmt = 0
    for i, l in enumerate(lines):
        st = l.lstrip()
        if in_cmt == 0 and l and not l[0].isspace() and not l.startswith("--") and not l.startswith(")") \
           and not l.startswith("|") and not l.startswith("·"):
            starts.append(i)
        in_cmt += l.count("/-") - l.count("-/")
        if in_cmt < 0: in_cmt = 0
    starts.append(n)
    blocks = [(starts[k], starts[k+1]) for k in range(len(starts)-1)]
    # merge prefix blocks (open ... in / attributes alone) into following block
    merged = []
    pend = None
    for (a, b) in blocks:
        txt = "\n".join(lines[a:b]).strip()
        if PREFIX.match(lines[a].strip()) and b - a == 1 + sum(1 for x in lines[a+1:b] if not x.strip()):
            pend = a if pend is None else pend; continue
        if pend is not None: a = pend; pend = None
        merged.append((a, b))
    # per block: kept / deletable
    info = {i: [] for i in range(len(merged))}
    for d in ds:
        sl = d["sl"] - 1
        for i, (a, b) in enumerate(merged):
            if a <= sl < b: info[i].append(d["keep"]); break
    anykept = any(any(v) for v in info.values())
    deleted_names = set(); kept_names = set()
    for d in ds:
        short = d["c"].split(".")[-1]
        (kept_names if d["keep"] else deleted_names).add(short)
    deleted_names -= kept_names
    deleted_names = {x for x in deleted_names if len(x) > 2 and not x.startswith("_") and not x.startswith("inst")}
    keep_mask = [True] * n
    for i, (a, b) in enumerate(merged):
        head = lines[a].strip()
        drop = False
        if info[i]:
            drop = not any(info[i])
        elif DROP.match(head) or re.match(r"^(?:open\b.*\bin|set_option\b.*\bin|@\[[^\]]*\])\s*$", head) and DROP.match(" ".join(lines[a+1:b]).strip() or "x"):
            drop = True
        elif re.match(r"^(attribute|variable|local notation|notation|scoped notation|infix|infixl|infixr|prefix|postfix)\b", head):
            words = set(re.findall(r"[A-Za-z_][\w']*", "\n".join(lines[a:b])))
            if words & deleted_names: drop = True
        if drop:
            for j in range(a, b): keep_mask[j] = False
            removed += 1
    if not anykept:
        new = [l for l in lines if l.startswith("import ")]
        emptied += 1
    else:
        new = [l for j, l in enumerate(lines) if keep_mask[j]]
    newtxt = "\n".join(new) + "\n"
    if newtxt != "\n".join(lines) + ("\n" if not lines[-1] == "" else ""):
        op = path(out, m); os.makedirs(os.path.dirname(op), exist_ok=True)
        open(op, "w", encoding="utf-8").write(newtxt)
print("removed", removed, "blocks; emptied", emptied, "files")
