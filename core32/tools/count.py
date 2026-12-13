"""count tokens of editable files (overlay applied). usage: count.py prune_report.json SRC_DIR [extra files]"""
import json, sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
import pr_lightweight_checks as p
rep = json.load(open(sys.argv[1])); src = sys.argv[2]
T0 = 607551; t = 0
for m in rep["editable"]:
    t += p.count_normalized_tokens(open(os.path.join(src, *m.split(".")) + ".lean", encoding="utf-8").read())
for f in sys.argv[3:]: t += p.count_normalized_tokens(open(f).read())
s = 100-50/(1+0.5*math.log10(T0/t)) if t <= T0 else 50/(1+0.5*math.log10(t/T0))
print(f"TOKENS {t} SCORE {s:.2f} files {len(rep['editable'])}")
