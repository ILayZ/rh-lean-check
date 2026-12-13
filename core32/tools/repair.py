"""Restore failing files from originals. usage: repair.py build.log ORIG_SRC SRC OUT_PRUNED round"""
import re, sys, os, shutil
log, orig, src, pruned, rnd = sys.argv[1:6]
bad = set(re.findall(r"error: (?:\./)?src/(\S+?\.lean):", open(log, errors="replace").read()))
restored = []
for f in sorted(bad):
    p = os.path.join(pruned, f)
    if os.path.exists(p):
        os.remove(p); shutil.copy(os.path.join(orig, f), os.path.join(src, f)); restored.append(f)
    elif int(rnd) >= 1:
        # file already original: restore its direct project imports that were pruned
        for imp in re.findall(r"^import (\S+)", open(os.path.join(src, f)).read(), re.M):
            q = imp.replace(".", "/") + ".lean"
            if os.path.exists(os.path.join(pruned, q)):
                os.remove(os.path.join(pruned, q)); shutil.copy(os.path.join(orig, q), os.path.join(src, q)); restored.append(q)
print("bad", len(bad), "restored", len(restored))
open(os.environ.get("GITHUB_ENV", "/dev/null"), "a").write(f"RESTORED={len(restored)}\n")
