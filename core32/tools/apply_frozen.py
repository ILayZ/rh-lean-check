"""Remove officially frozen modules (Bohrium frozen_upstream_manifest.json) from prune_report editable list.
usage: apply_frozen.py prune_report.json manifest.json"""
import json, sys
rep = json.load(open(sys.argv[1])); man = json.load(open(sys.argv[2]))["files"]
fz = {p[:-5].replace("/", ".") for p in man}
before = len(rep["editable"])
rep["editable"] = [m for m in rep["editable"] if m not in fz]
rep["frozen"] = sorted(set(rep["frozen"]) | fz)
json.dump(rep, open(sys.argv[1], "w"))
print(f"official frozen {len(fz)}; editable {before} -> {len(rep['editable'])}")
