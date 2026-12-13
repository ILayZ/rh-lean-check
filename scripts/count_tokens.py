import sys, math
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pr_lightweight_checks as p
T0=10193
for f in sys.argv[1:]:
    t=p.count_tokens(open(f).read()) if hasattr(p,'count_tokens') else None
    if t is None:
        import inspect
        fn=[v for k,v in vars(p).items() if callable(v) and 'TOKEN_RE' in (v.__doc__ or '')][0]; t=fn(open(f).read())
    s=100-50/(1+0.5*math.log10(T0/t)) if t<=T0 else 50/(1+0.5*math.log10(t/T0))
    print(f, t, round(s,2))
