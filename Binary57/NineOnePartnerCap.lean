import Binary57.SeparatedPairs
import Binary57.NineOneRootHeights
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

 

theorem outside_partner_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (b:F) (y:Word 4) (r:Word 2) :
    let z:=M.e (bits2 b 1,y)
    8*D.ht z r≤20+4*((D.qBase z).val:ℤ)+2*D.layerMass z-
      (D.layerMass (M.e (bits2 0 1,y))+D.layerMass (M.e (bits2 1 1,y))) := by
  dsimp only
  let z:=M.e (bits2 b 1,y)
  let c:=D.word z r
  have nz:z≠0:=by
    intro e
    exact (by decide : ∀ b:F,bits2 b 1≠0) b (congrArg Prod.fst (M.e.map_eq_zero_iff.mp e))
  obtain ⟨j,hj⟩:=active_bit (show c≠0 from fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
  let X:=F×Word 2
  let L (u:X):C:=D.word (M.e (bits2 u.1 0,0)) u.2
  let H:Finset X:=Finset.univ.erase 0
  have inj:Function.Injective L:=by
    intro x y h
    have p:=D.coords.injective h
    have q:=M.e.injective (congrArg Prod.fst p)
    have t:=congrArg (fun p:Word 2×Word 4=>p.1 0) q
    change x.1=y.1 at t
    exact Prod.ext t (congrArg (fun p:Word 6×Word 2=>p.2) p)
  have l0:L 0=0:=by
    have q:bits2 0 0=0:=by decide
    change D.coords (M.e (bits2 0 0,0),0)=0
    rw [q,show ((0:Word 2),(0:Word 4))=0 from rfl,map_zero]
    exact D.coords.map_zero
  have lbit (u:X):(L u).val M.G.p=0:=by
    rw [M.G.zero_at ev,←M.image,D.anis_split_pair ev M.e M.form]
    exact (by decide : ∀ b:F,qPair xy (bits2 b 0)+wPair 0 0=0) u.1
  have cbit:c.val M.G.p=1:=by
    rw [M.G.zero_at ev,←M.image,D.anis_split_pair ev M.e M.form]
    exact (by decide +kernel : ∀ b:F,∀ y:Word 4,qPair xy (bits2 b 1)+wPair 0 y=1) b y
  have hz (u:X) (hu:u≠0):height (L u).val=1:=by
    rcases Binary60.Low.bitCases u.1 with p|p
    · have u2:u.2≠0:=fun h=>hu (Prod.ext p h)
      change D.ht (M.e (bits2 u.1 0,0)) u.2=1
      rw [p,show (bits2 0 0, (0:Word 4))=0 by decide,map_zero]
      exact M.nine_one_root_heights hk hd ev br m _ u2
    · change D.ht (M.e (bits2 u.1 0,0)) u.2=1
      rw [p,show bits2 1 0=xy by decide,M.image]
      exact M.nine_one_axis_heights hk ev br m six u.2
  have add (u:X):L u+c=D.word (M.e (bits2 (u.1+b) 1,y)) (u.2+r):=by
    change D.coords (M.e (bits2 u.1 0,0),u.2)+D.coords (M.e (bits2 b 1,y),r)=_
    rw [←map_add,Prod.mk_add_mk,←map_add,Prod.mk_add_mk,zero_add,
       show ∀ a b:F,bits2 a 0+bits2 b 1=bits2 (a+b) 1 by decide]
    rfl
  have empty (u:X) (mu:u∈H):L u≠0:=fun e=>
    (Finset.mem_erase.mp mu).1 (inj (e.trans l0.symm))
  have nec (u:X) (_:u∈H):L u≠c:=by
    intro eu
    exact zero_ne_one ((lbit u).symm.trans ((congrArg (fun w:C=>w.val M.G.p) eu).trans cbit))
  have sep (u:X) (_:u∈H) (v:X) (_:v∈H):L u+c≠L v:=by
    intro eq
    have k:=congrArg (fun w:C=>w.val M.G.p) eq
    change (L u).val M.G.p+c.val M.G.p=(L v).val M.G.p at k
    rw [lbit,lbit,cbit,zero_add] at k
    exact one_ne_zero k
  have lb := products_of_separated hd ev c j hj H L inj empty nec sep
  have row (u:X) (hu:u∈H):
      height (L u).val*height (L u+c).val=D.ht (M.e (bits2 (u.1+b) 1,y)) (u.2+r):=by
    rw [hz u (Finset.mem_erase.mp hu).1,one_mul,add]
    rfl
  rw [Finset.sum_congr rfl row] at lb
  let f (u:X):ℤ:=D.ht (M.e (bits2 u.1 1,y)) u.2
  have total:=Equiv.sum_comp (Equiv.addRight ((b,r):X)) f
  change (∑ u:X,D.ht (M.e (bits2 (u.1+b) 1,y)) (u.2+r))=∑ u:X,f u at total
  have product : (∑ u:X,f u)=∑ a:F,∑ b:Word 2,f (a,b):=Fintype.sum_prod_type f
  rw [product] at total
  have T (h:F→ℤ):∑ a:F,h a=h 0+h 1:=by
    rw [show (Finset.univ:Finset F)={0,1} by decide,Finset.sum_pair zero_ne_one]
  rw [T] at total
  have cut:=Finset.sum_erase_add (s:=Finset.univ) (fun u:X=>D.ht (M.e (bits2 (u.1+b) 1,y)) (u.2+r)) (Finset.mem_univ 0)
  change (∑ u∈H,D.ht (M.e (bits2 (u.1+b) 1,y)) (u.2+r))+D.ht (M.e (bits2 (0+b) 1,y)) (0+r)=_ at cut
  rw [zero_add,zero_add,total] at cut
  have eq:=M.outside_product hk ev hf hi br hr b y r j hj
  change products c j=_ at eq
  change (∑ u∈H,D.ht (M.e (bits2 (u.1+b) 1,y)) (u.2+r))+D.ht z r=
    D.layerMass (M.e (bits2 0 1,y))+D.layerMass (M.e (bits2 1 1,y)) at cut
  dsimp only [z] at cut
  omega

end Binary57.Chart.OneProjection
