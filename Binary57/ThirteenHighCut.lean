import Binary57.CutGeometry
namespace Binary57.CutGeometry
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

theorem ell_pair_formula : ∀ x y:Word 4,ellPair x y=
    x 0*y 1+y 0*x 1+x 0*y 2+y 0*x 2+x 0*y 3+y 0*x 3+
    x 1*y 2+y 1*x 2+x 1*y 3+y 1*x 3+x 2*y 3+y 2*x 3 :=by decide +kernel

theorem ell_pair_add (a b c:Word 4):ellPair (a+b) c=ellPair a c+ellPair b c:=by
  simp only [ell_pair_formula,Pi.add_apply]
  ring

theorem ell_pair_sym (a b:Word 4):ellPair a b=ellPair b a:=by simp only [ell_pair_formula]; ring

theorem ell_pair_alt : ∀ a:Word 4,ellPair a a=0:=by decide

theorem ell_add (a b:Word 4):ell4 (a+b)=ell4 a+ell4 b+ellPair a b:=
  (by decide : ∀ x y z:F,x=y+z+(x+y+z)) (ell4 (a+b)) (ell4 a) (ell4 b)

theorem missing_sum (Z:Finset (Word 6)) (sub:Z⊆fixedCut) (x:Word 6) :
    eval (fixedCut \ Z) x+eval Z x=eval fixedCut x :=
  Finset.sum_sdiff (f:=fun z=>(cutPair z x).val) sub

theorem full_thirteen_cut (Z:Finset (Word 6)) (n:Z.card=13) (sing:∀ x∈Z,q4Model x=0)
    (at13:eval Z axis=13) (bounds:∀ x≠0,6≤(eval Z x:ℤ)+2*(q4Model x).val) : False := by
  have card: (Z∩fixedCut).card=13:=(cut_eval Z).resolve_right
    (fun ⟨x,hx,h⟩=>zero_ne_one ((sing x hx).symm.trans h)) |>.symm.trans at13
  have eq:Z∩fixedCut=Z:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have sub:Z⊆fixedCut:=fun x hx=>(Finset.mem_inter.mp (show x∈Z∩fixedCut from eq.symm ▸ hx)).2
  have c:(fixedCut \ Z).card=3:=by rw [Finset.card_sdiff_of_subset sub,fixedCut_card,n]
  obtain ⟨z1,z2,z3,n12,n13,n23,Z3⟩:=Finset.card_eq_three.mp c
  let a:=unpack z1
  let b:=unpack z2
  let c:=unpack z3
  have la:z1=label a:=(label_spec z1).mp (Finset.mem_sdiff.mp (show z1∈fixedCut \ Z by rw [Z3]; simp)).1
  have lb:z2=label b:=(label_spec z2).mp (Finset.mem_sdiff.mp (show z2∈fixedCut \ Z by rw [Z3]; simp)).1
  have lc:z3=label c:=(label_spec z3).mp (Finset.mem_sdiff.mp (show z3∈fixedCut \ Z by rw [Z3]; simp)).1
  have distinct (x:Word 6):eval (fixedCut \ Z) x=(cutPair z1 x).val+(cutPair z2 x).val+(cutPair z3 x).val :=by
    unfold eval
    rw [Z3,Finset.sum_insert (by simp [n12,n13]),Finset.sum_pair n23]
    omega
  have notSame (y:Word 4) (ny:y≠0) (sy:ell4 y=0) :
      ¬(ellPair a y=ellPair b y ∧ ellPair a y=ellPair c y) := by
    rintro ⟨ab,ac⟩
    let i:F:=1+ellPair a y
    let x:=inside y i
    have atI:ellPair a y+i=1:=(by decide : ∀ a:F,a+(1+a)=1) _
    have val1:cutPair z1 x=1:=by rw [la,inside_eval]; exact atI
    have val2:cutPair z2 x=1:=by rw [lb,inside_eval,←ab]; exact atI
    have val3:cutPair z3 x=1:=by rw [lc,inside_eval,←ac]; exact atI
    have diff:=missing_sum Z sub x
    rw [distinct,val1,val2,val3,ZMod.val_one,inside_count y ny i] at diff
    have top:=bounds x (inside_ne y ny i)
    rw [inside_sing,sy,ZMod.val_zero] at top
    omega
  let d:=a+b
  let e:=a+c
  have nd:d≠0:=fun h=>n12 (la.trans ((congrArg label ((add_eq_zero_iff_eq _ _).mp h)).trans lb.symm))
  have ne:e≠0:=fun h=>n13 (la.trans ((congrArg label ((add_eq_zero_iff_eq _ _).mp h)).trans lc.symm))
  have de:d≠e:=fun h=>n23 (lb.trans ((congrArg label (add_left_cancel h)).trans lc.symm))
  have bp:ellPair d e=1:=by
    apply (Binary60.Low.bitCases _).resolve_left
    intro h
    have rule (y:Word 4) (yd:ellPair d y=0) (ye:ellPair e y=0):
        ellPair a y=ellPair b y ∧ ellPair a y=ellPair c y:=by
      change ellPair (a+b) y=0 at yd
      change ellPair (a+c) y=0 at ye
      rw [ell_pair_add] at yd ye
      exact ⟨(by decide : ∀ a b:F,a+b=0→a=b) _ _ yd,
        (by decide : ∀ a b:F,a+b=0→a=b) _ _ ye⟩
    rcases Binary60.Low.bitCases (ell4 d) with sd|sd
    · exact notSame d nd sd (rule d (ell_pair_alt _) ((ell_pair_sym _ _).trans h))
    rcases Binary60.Low.bitCases (ell4 e) with se|se
    · exact notSame e ne se (rule e h (ell_pair_alt _))
    have sy:ell4 (d+e)=0:=by rw [ell_add,sd,se,h]; decide
    have nny:d+e≠0:=fun r=>de ((add_eq_zero_iff_eq _ _).mp r)
    apply notSame _ nny sy
    have y1:ellPair (d+e) d=0:=by rw [ell_pair_add,ell_pair_alt,ell_pair_sym e d,h,zero_add]
    have y2:ellPair (d+e) e=0:=by rw [ell_pair_add,ell_pair_alt,h,add_zero]
    exact rule _ ((ell_pair_sym _ _).trans y1) ((ell_pair_sym _ _).trans y2)
  have place : ∀ d e:Word 4,ellPair d e=1→
      (Finset.univ.filter (fun w:Word 4=>ell4 w=0 ∧ ell4 (w+d)=0 ∧ ell4 (w+e)=0)).Nonempty:=by decide +kernel
  obtain ⟨w,mw⟩:=place d e bp
  obtain ⟨h0,h1,h2⟩:ell4 w=0 ∧ ell4 (w+d)=0 ∧ ell4 (w+e)=0:=(Finset.mem_filter.mp mw).2
  let x:=outsideWord (w+a)
  have addself (x:Word 4):x+x=0:=(add_eq_zero_iff_eq _ _).mpr rfl
  have A:cutPair z1 x=1:=by
    change cutPair z1 (outsideWord (w+a))=1
    rw [la,outside_eval,show a+(w+a)=w by rw [add_comm a (w+a),add_assoc,addself,add_zero],h0,add_zero]
  have B:cutPair z2 x=1:=by
    change cutPair z2 (outsideWord (w+a))=1
    rw [lb,outside_eval,show b+(w+a)=w+d by dsimp only [d]; abel,h1,add_zero]
  have C':cutPair z3 x=1:=by
    change cutPair z3 (outsideWord (w+a))=1
    rw [lc,outside_eval,show c+(w+a)=w+e by dsimp only [e]; abel,h2,add_zero]
  have count:=missing_sum Z sub x
  rw [distinct,A,B,C',ZMod.val_one,outside_count] at count
  have nx:x≠0:=by
    intro v
    have t:=nonsing_outside (w+a)
    change q4Model x=1 at t
    rw [v,show q4Model 0=0 by decide] at t
    exact zero_ne_one t
  have t:=bounds x nx
  rw [nonsing_outside,ZMod.val_one] at t
  omega
end Binary57.CutGeometry
