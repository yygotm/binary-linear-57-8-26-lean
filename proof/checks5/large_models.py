"""Explicit models deduced from the ranks of the six- and eight-point auxiliary evaluations."""
from functools import reduce
from operator import xor
from seven_scalar import dot, pivots, span

def b6_r4_sing(m,case):
    def q(x):return dot(x&3,x>>2&3)^int(x>>4!=0)
    def active(z):
        l,w=(z>>2)&3,z>>4
        if m!=15:return w not in (0,l)
        return bool((w&1 or l&1) and (w&2 or l&2))
    Y={z for z in range(1,64) if not q(z) and active(z)}
    if m==11: s=1+4+32 # l=1,w=2
    elif m==13:s=(1,4)[case] # K, or nonzero l with w=0
    else:s=(1+4+32,12)[case] # l=1,w=2; l=3,w=0
    assert len(Y) in (12,16) and (s in Y)==(m!=13)
    return q,Y^{s},s
def b6_r4_n13():
    # Weight-two axes in E3 + E3. Elliptic form with frame
    # (a,0),(b,0),(0,d),(a,e),(b,d+e).
    frame={1,2,4,1+8,2+12}
    def q(x):return int((x&15)!=0 and x&15 not in frame)^int(x>>4==3)
    Z={x for x in range(1,64) if not q(x) and x&3 and x&12}
    return q,Z,48
def b6_r5_positive(m,typ):
    # s and z form the distinguished plane. The image of s in even 6 is its all-one word.
    def encode(x):
        if typ==1:
            return x+((x.bit_count()%2)<<4)
        a,b=x&3,x>>2
        return a+((a.bit_count()%2)<<2)+(b<<3)+((b.bit_count()%2)<<5)
    F=[(31^(1<<i))&15 for i in range(5)]
    if typ==1:
        frame={(1<<i | 1<<((i+1)%5))&15 for i in range(5)} if m==11 else {F[0],F[1],5,12,10}
    elif m==11:frame={1,2,4,1+8,2+12}
    else:frame={1,1+4,3+4,1+8,2+8} # missing x=2,3
    assert len(frame)==5 and reduce(xor,frame)==0
    def q(x):
        w=x&15;r=x>>4
        return int(bool(w) and w not in frame) ^ int(r==2)  # z=16 singular, s=32 nons, s+z singular
    def weight(x):
        e=encode(x&15)^(63 if x&32 else 0)
        return e.bit_count()
    Z={x for x in range(1,64) if not q(x) and weight(x)>=4}
    return q,Z,32
def model_r5_sing(m):
    # E6 bits 0,1 = pair ; bits 2--5 = block of four. L is even in each.
    a,u=3,63
    edges={ (1<<i)|(1<<j) for i in (2,3) for j in (4,5) }
    critical=(1<<2)|(1<<4)
    fw={u} | {e ^ (u if ((e==critical)==(m!=15)) else 0) for e in edges}
    # W input low four: bit0=pair parity choice aa; bits1--3 free even-4
    def enc(w):
        l=w>>1
        return (a*(w&1)) | ((l+((l.bit_count()%2)<<3))<<2)
    def Q(w):return int(w!=0 and enc(w) not in fw)
    def q(x):return Q(x&15)^int(x>>4==3)
    # z=16; d=32 maps to e0+e2, assumed singular.
    def im(x):return enc(x&15)^ (5 if x&32 else 0)
    F={x for x in range(1,64) if not q(x) and im(x).bit_count()>=4}
    return q,F,im,fw,enc
def a28_r5_s11(code):
 q,Y,im,fw,enc=model_r5_sing(11)
 critical=4+16
 if code<2:
  target=(63,63^critical)[code]
  s=next(x for x in range(16) if enc(x)==target)
 else:
  missing=(4,8)[code-2]
  target=1|(60^missing)
  w=next(x for x in range(16) if im(32+x)==target)
  s=32+w+16*q(32+w)
 assert s in Y
 return q,Y-{s},s
def a24_r6_11():
 # E3 + E5, coordinates A0..2, D3..7. Pairs 01 and 34 have label one ; 56 has label two.
 ta,tb,tc=3,24,96
 K=(ta^tb,tc)
 def enc(v):
  a,b=v&3,v>>2
  return a+((a.bit_count()%2)<<2)+((b+((b.bit_count()%2)<<4))<<3)
 T=ta^tb^tc
 s=255^1^8
 gamma={0,ta,tb,tc,s,s^T}
 def lbits(x):return tuple(dot(x,k) for k in K)
 def q(v):
  x=enc(v)
  return (x.bit_count()//2)%2 ^ int(any(lbits(x)))
 Z=set()
 for v in range(1,64):
  x=enc(v); wa=12 if any(lbits(x)) else 8+8*int(x in gamma)
  num=wa+2*x.bit_count()-16-4*q(v)
  assert num%8==0
  if num//8-int(x==s)==1:Z.add(v)
 return q,Z,next(v for v in range(64) if enc(v)==s)
def a24_r4_11():
 def q(v):return int(bool(v&3))^int(bool(v&12))^int(bool(v&48))
 Z=set()
 for v in range(1,64):
  x,y,r=v&3,v>>2&3,v>>4
  lx,ly=x&1,y&1
  wb=(2 if x else 4*(ly^(r&1)))+(2 if y else 4*(lx^(r>>1)))
  qa=dot(x,y)^lx^ly
  wa=12 if r else 16-8*qa
  num=wa+2*wb-16-4*q(v)
  assert num%8==0
  if num//8-int(v==48)==1:Z.add(v)
 return q,Z,48

def a28_r5_s15(code):
 q,Y,im,fw,enc=model_r5_sing(15)
 e=4+16
 if code<4:
  target=(63,63^(8+32),63^(4+32),63^(4+32))[code]
  w=next(x for x in range(16) if enc(x)==target)
  s=w ^ (16 if code==3 else 0)
 else:
  missing=(4,8)[code-4];target=1|(60^missing)
  w=next(x for x in range(16) if im(32+x)==target)
  s=32+w+16*q(32+w)
 assert s in Y
 return q,Y-{s},s
def a24_r6_15(case):
  def enc(v):
   a,b=v&3,v>>2
   return a+((a.bit_count()%2)<<2)+((b+((b.bit_count()%2)<<4))<<3)
  def mask(*points):return sum(1<<i for i in points)
  def F(i,j):return 255^mask(i,j)
  def tri(x,y):return {x,y,x^y}
  if case<2:
   if case==0:
    K=(mask(3,4),mask(5,6));u,v,w,inactive=0,1,2,7
    p,r=mask(3,4),mask(5,6)
   else:
    K=(mask(0,1),mask(6,7));u,v,w,inactive=3,4,5,2
    p,r=mask(0,1),mask(6,7)
   s=F(u,inactive)
   omega=tri(F(v,inactive),mask(v,w)^p) | tri(F(w,inactive),mask(v,w)^r)
  elif case==2:
   K=(mask(0,1,3,4),mask(5,6))
   s=F(0,3); omega=tri(F(0,4),F(1,3)) | tri(F(2,7),F(1,4))
  else:
   K=(mask(0,2,3,4,5,7),mask(1,2,6,7))
   s=F(0,3); omega=tri(F(0,4),F(1,6)) | tri(F(0,5),F(2,7))
  def outside(x):return any(dot(x,k) for k in K)
  def q(v):
   x=enc(v)
   return (x.bit_count()//2)%2 ^ int(outside(x))
  Z=set()
  for v in range(1,64):
   x=enc(v); wa=12 if outside(x) else 16-8*int(x in omega)
   num=wa+2*x.bit_count()-16-4*q(v)
   assert num%8==0
   if num//8-int(x==s)==1:Z.add(v)
  return q,Z,next(v for v in range(64) if enc(v)==s)
def a24_r4_15(case):
 def q(v):return int(bool(v&3))^int(bool(v&12))^int(bool(v&48))
 Z=set()
 for v in range(1,64):
  x,y,r=v&3,v>>2&3,v>>4
  mu=x&1 if case else 0
  la=y>>1 if case==2 else 0
  wb=(2 if x else 4*(la^(r&1)))+(2 if y else 4*(mu^(r>>1)))
  qa=dot(x,y)^mu^la
  wa=12 if r else 16-8*qa
  num=wa+2*wb-16-4*q(v)
  assert num%8==0
  if num//8-int(v==48)==1:Z.add(v)
 return q,Z,48

def a28_r5_s13(code):
 q,Y,im,fw,enc=model_r5_sing(13)
 if code==0:s=16
 elif code<4:
  target=(8^32) if code==1 else (4^32)
  s=next(x for x in range(16) if enc(x)==target)^(16 if code==3 else 0)
 else:
  target=1|(4 if code==4 else 8)
  w=next(x for x in range(16) if im(32+x)==target)
  s=32+w+16*q(32+w)
 assert s not in Y and not q(s)
 return q,Y|{s},s
def a28_r5_n13(size):
 F=[(31^(1<<i))&15 for i in range(5)]
 frame={F[0],F[1],5,12,10} if size==1 else {1,1+4,3+4,1+8,2+8}
 def q(v):return int((v&15)!=0 and v&15 not in frame)^int(v>>4==1)
 def enc(v):
  w=v&15
  if size==1:x=w+(w.bit_count()%2<<4)
  else:
   a,b=w&3,w>>2
   x=a+((a.bit_count()%2)<<2)+(b<<3)+((b.bit_count()%2)<<5)
  return x^(63 if v&32 else 0)
 return q,{v for v in range(1,64) if not q(v) and enc(v).bit_count()>=4},16
def a24_r6_13(case):
 def mask(*ii):return sum(1<<i for i in ii)
 def enc(v):
  a,b=v&3,v>>2
  return a+((a.bit_count()%2)<<2)+((b+(b.bit_count()%2<<4))<<3)
 if case in (0,1):
  ta,tb,tc=3,24,96
  K=(ta^tb,tc)
  s=(ta,tb)[case]
  gamma={0,(tb,ta)[case],tc,s^tc, mask(2,7,0,3),mask(2,7,1,4)}
 else:
  K=(mask(0,2,3,4,5,7),mask(1,2,6,7))
  s=mask(3,4);gamma={0,mask(3,5),mask(4,5),mask(1,6,2,7),mask(0,1,6,3),mask(0,2,7,4)}
 def outside(x):return any(dot(x,k) for k in K)
 def q(v):
  x=enc(v)
  return (x.bit_count()//2)%2^int(outside(x))
 Z=set()
 for v in range(1,64):
  x=enc(v);wa=12 if outside(x) else 8+8*int(x in gamma)
  num=wa+2*x.bit_count()-16-4*q(v)
  assert num%8==0
  if num//8+int(x==s)==1:Z.add(v)
 return q,Z,next(v for v in range(64) if enc(v)==s)
def a24_r5_13():
 # Coordinates S 0, A 1,2 ; B 3,4 ; D 5,6,7. B3-bit = D7-bit on the four-space.
 def mask(*ii):return sum(1<<i for i in ii)
 P,Q=mask(1,2),mask(5,6)
 gamma={0,P,Q,mask(3,4,7,5),mask(0,1,3,7),mask(0,2,4,6)}
 def ls(x):
  masks=[1,P,mask(3,4),mask(5,6,7)]
  return len({dot(x,d) for d in masks})==1 and dot(x,mask(3,7))==0
 # Gaussian elimination for a basis of the explicit four-dimensional kernel.
 basis=list(pivots(x for x in range(256) if ls(x)).values())
 L=span(basis)
 assert len(L)==16
 def q(v):return (L[v&15].bit_count()//2)%2 ^ int(v>>4!=0)
 Z=set()
 for v in range(1,64):
  l=L[v&15];r=v>>4
  x=l^(mask(1,2,3,4) if r&2 else 0)
  wa=12 if r else 8+8*int(l in gamma)
  num=wa+2*x.bit_count()-16-4*q(v)
  assert num%8==0
  if num//8+int(v==16)==1:Z.add(v)
 return q,Z,16

