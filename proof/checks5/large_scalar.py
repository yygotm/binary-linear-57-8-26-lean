"""Exact scalar verifications for Sections 20 onward."""
from pathlib import Path
import json
import sys
from nine_nonzero import check
from large_models import (b6_r4_sing, b6_r5_positive, b6_r4_n13,
                          a28_r5_s11, a24_r6_11, a24_r4_11)


def cases11():
    yield "11-24-r6", a24_r6_11()
    yield "11-24-r4", a24_r4_11()
    yield "11-28-r4-s", b6_r4_sing(11,0)
    for size in (1,3):
        yield f"11-28-r5-n{size}", b6_r5_positive(11,size)
    for i in range(4):
        yield f"11-28-r5-s{i}", a28_r5_s11(i)


def run(m, models, regenerate, extra=None):
    path=Path(__file__).with_name(f"large_{m}_certificates.json")
    data={} if regenerate else json.loads(path.read_text(encoding="utf-8"))
    for name, model in models:
        check(name,model,data,regenerate,m,extra)
    if regenerate:
        path.write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n",encoding="utf-8")


def cases15():
    from large_models import a24_r4_15, a24_r6_15, a28_r5_s15
    for i in range(4):
        yield f"15-24-r6-{i}", a24_r6_15(i)
    for i in range(3):
        yield f"15-24-r4-{i}", a24_r4_15(i)
    for i in range(2):
        yield f"15-28-r4-s{i}", b6_r4_sing(15,i)
    for t in (1,3):
        yield f"15-28-r5-n{t}", b6_r5_positive(15,t)
    for i in range(6):
        yield f"15-28-r5-s{i}", a28_r5_s15(i)


def cases13():
    from large_models import a24_r6_13, a24_r5_13, a28_r5_n13, a28_r5_s13
    for i in range(3):
        yield f"13-24-r6-{i}", a24_r6_13(i)
    yield "13-24-r5", a24_r5_13()
    for i in range(2):
        yield f"13-28-r4-s{i}", b6_r4_sing(13,i)
    yield "13-28-r4-n", b6_r4_n13()
    for t in (1,3):
        yield f"13-28-r5-n{t}", a28_r5_n13(t)
    for i in range(6):
        yield f"13-28-r5-s{i}", a28_r5_s13(i)


if __name__=="__main__":
    if "15" in sys.argv:
        from joint_cost import extra
        run(15,cases15(),"--certify" in sys.argv,extra)
    elif "13" in sys.argv:
        from joint_cost import extra
        run(13,cases13(),"--certify" in sys.argv,extra)
    else:
        run(11,cases11(),"--certify" in sys.argv)
