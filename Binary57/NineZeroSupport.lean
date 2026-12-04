import Binary57.NineZeroAllEven
import Binary57.ChartSupport
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux Binary57.LocalPrices.JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:Data} (M:MassModel D T.height)

theorem height_parities (x:Word 6)
    (bits:∀ i:Fin 3,hbit M (threeDirections i) x=0)
    (even:2∣D.layerMass (M.coord x)) :
    ∀ r:Word 2,(D.ht (M.coord x) r:F)=(D.ht (M.coord x) 0:F) := by
  let t (r:Word 2):F:=D.ht (M.coord x) r
  have q:=bits 0
  have p:=bits 1
  have pq:=bits 2
  change (D.halfMass (M.coord x) r01:F)=0 at q
  change (D.halfMass (M.coord x) r10:F)=0 at p
  change (D.halfMass (M.coord x) r11:F)=0 at pq
  simp only [halfMass,sum_four,Int.cast_add,
    show dot r01 0=0 by decide,show dot r01 r01=1 by decide,
    show dot r01 r10=0 by decide,show dot r01 r11=1 by decide,
    show dot r10 0=0 by decide,show dot r10 r01=0 by decide,
    show dot r10 r10=1 by decide,show dot r10 r11=1 by decide,
    show dot r11 0=0 by decide,show dot r11 r01=1 by decide,
    show dot r11 r10=1 by decide,show dot r11 r11=0 by decide,
    zero_ne_one,ite_true,ite_false,Int.cast_zero,zero_add,add_zero] at q p pq
  change t r01+t r11=0 at q
  change t r10+t r11=0 at p
  change t r01+t r10=0 at pq
  have v:(D.layerMass (M.coord x):F)=0:=by
    have e: (D.layerMass (M.coord x))%2=0:=Int.emod_eq_zero_of_dvd even
    apply (ZMod.val_eq_zero _).mp
    have h:=ZMod.val_intCast (D.layerMass (M.coord x)) (n:=2)
    omega
  unfold layerMass at v
  rw [sum_four] at v
  simp only [Int.cast_add] at v
  change t 0+t r01+t r10+t r11=0 at v
  have same:= (by decide : ∀ a b c d:F,a+b+c+d=0→b+c=0→b+d=0→c+d=0→
    b=a ∧ c=a ∧ d=a) _ _ _ _ v pq q p
  intro r
  rcases ((by decide : ∀ r:Word 2,r=0 ∨ r=r01 ∨ r=r10 ∨ r=r11) r) with rfl|rfl|rfl|rfl
  · rfl
  · exact same.1
  · exact same.2.1
  · exact same.2.2

theorem high_fibre_test (V:Verified T) (qb:∀ x:Word 6,(D.qBase (M.coord x)).val=T.quad x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (m:D.nConst=9)
    (bits:∀ i:Fin 3,∀ x:Word 6,hbit M (threeDirections i) x=0) (x:Word 6) (nx:x≠0)
    (odd:(D.ht (M.coord x) 0:F)≠0) :
    D.layerMass (M.coord x)=4 ∧ D.loss (M.coord x) r01+D.loss (M.coord x) r10+
      D.loss (M.coord x) r11=12 := by
  let z:=M.coord x
  have eq:D.layerMass z=T.height x:=M.off x nx
  have shape:=V.shape.1 (idxFin x)
  have mass:D.layerMass z=0 ∨ D.layerMass z=2 ∨ D.layerMass z=4 ∨
      D.layerMass z=6:=by
    change D.layerMass z=(T.heights (idxFin x):ℤ) at eq
    omega
  have e2:(2:ℤ)∣D.layerMass z:=by rcases mass with h|h|h|h <;> rw [h] <;> decide
  have p:=height_parities M x (fun i=>bits i x) e2
  have tl (r:Word 2):1≤D.ht z r:=by
    have b:D.word z r≠0:=fun h=>nx (M.coord.map_eq_zero_iff.mp (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h)))
    have pos:0≤D.ht z r:=height_nonneg_word hd ev _ b
    have hn:(D.ht z r:F)≠0:=(p r).trans_ne odd
    by_contra! neg
    have zz:D.ht z r=0:=by omega
    rw [zz,Int.cast_zero] at hn
    exact hn rfl
  have low:D.layerMass z≥4:=by
    rw [layerMass,sum_four]
    have a:=tl 0; have b:=tl r01; have c:=tl r10; have d:=tl r11
    omega
  have no6:D.layerMass z≠6:=by
    intro six
    have val:(T.heights (idxFin x):ℤ)=6:=eq.symm.trans six
    have nat:T.heights (idxFin x)=6:=by exact_mod_cast val
    have bit:D.qBase z=1:=by
      apply ZMod.val_injective 2
      rw [qb,Data.quad,shape.2.2.2 nat,ZMod.val_one]
    have h:=D.heights_plane hk ev (by omega) z
    change 2*D.layerMass z=_ at h
    rw [six,m,bit,ZMod.val_one] at h
    obtain ⟨r,r0⟩:=D.high_nonsingular_zero hk hd ev hi hr br empty z bit (by omega)
    have u:=tl r
    omega
  have v4:D.layerMass z=4:=by omega
  have pairTotal:=v4
  rw [layerMass,sum_four] at pairTotal
  have a:=tl 0; have b:=tl r01; have c:=tl r10; have d:=tl r11
  refine ⟨v4,?_⟩
  rw [D.joint_loss,v4,sum_four,
    show D.ht z 0=1 by omega,show D.ht z r01=1 by omega,
    show D.ht z r10=1 by omega,show D.ht z r11=1 by omega]
  decide

end Binary57.NineZero
