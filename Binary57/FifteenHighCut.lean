import Binary57.ThirteenHighCut
import Binary57.FifteenCutObstruction
namespace Binary57.CutGeometry
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

theorem split_eval (Z:Finset (Word 6)) (x:Word 6) :
    eval (Z \ fixedCut) x+eval (Z∩fixedCut) x=eval Z x:=by
  have a:=Finset.sum_sdiff (f:=fun y=>(cutPair y x).val) (show Z∩fixedCut⊆Z from Finset.inter_subset_left)
  have eq:Z\(Z∩fixedCut)=Z\fixedCut:=by ext y; simp
  rw [eq] at a
  exact a

theorem outside_singular_coords : ∀ z:Word 6,q4Model z=0→z∉fixedCut→
    z=inside (unpack z) (z 4) ∧ ell4 (unpack z)=0:=by decide +kernel

theorem inside_inside : ∀ w y:Word 4,∀ a b:F,
    cutPair (inside w a) (inside y b)=ellPair w y:=by decide +kernel
theorem inside_outside : ∀ w y:Word 4,∀ a:F,
    cutPair (inside w a) (outsideWord y)=ellPair w y+a:=by decide +kernel

def frame5 (i:Fin 5):Word 4:=![![0,1,1,1],![1,0,1,1],![1,1,0,1],![1,1,1,0],![1,1,1,1]] i

theorem frame_forces (w d:Word 4) (q:ell4 w=0)
    (h:∀ y:Word 4,y≠0→ell4 y=0→ellPair w y=0→ellPair d y=1):ellPair d w=1 := by
  by_cases nw:w=0
  · subst w
    have datum:∀ i:Fin 5,frame5 i≠0 ∧ ell4 (frame5 i)=0 ∧ ellPair 0 (frame5 i)=0:=by decide +kernel
    have k (i:Fin 5):ellPair (frame5 i) d=1:=(ell_pair_sym _ _).trans (h _ (datum i).1 (datum i).2.1 (datum i).2.2)
    have sum:(∑ i:Fin 5,frame5 i)=0:=by decide +kernel
    have L (S:Finset (Fin 5)):ellPair (∑ i∈S,frame5 i) d=∑ i∈S,ellPair (frame5 i) d:=by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (by decide : ∀ d:Word 4,ellPair 0 d=0) d
      | insert a S an ih =>
        rw [Finset.sum_insert an,Finset.sum_insert an,ell_pair_add,ih]
    have endo:=L Finset.univ
    rw [sum,(by decide : ∀ d:Word 4,ellPair 0 d=0),Finset.sum_congr rfl (fun i _=>k i)] at endo
    exact ((by decide : (0:F)≠∑ i:Fin 5,(1:F)) endo).elim
  · exact h w nw q (ell_pair_alt w)

theorem fourteen_cut (Z:Finset (Word 6)) (n:Z.card=15) (sing:∀ x∈Z,q4Model x=0)
    (at14:eval Z axis=14) (bounds:∀ x≠0,7≤(eval Z x:ℤ)+2*(q4Model x).val) : False := by
  let K:=Z∩fixedCut
  have k:K.card=14:=(cut_eval Z).resolve_right
    (fun ⟨x,hx,h⟩=>zero_ne_one ((sing x hx).symm.trans h)) |>.symm.trans at14
  have s:K⊆fixedCut:=Finset.inter_subset_right
  have c:(fixedCut \ K).card=2:=by rw [Finset.card_sdiff_of_subset s,fixedCut_card,k]
  have d:(Z \ fixedCut).card=1:=by
    have e:=Finset.card_sdiff_add_card_inter Z fixedCut
    change (Z \ fixedCut).card+K.card=Z.card at e
    omega
  obtain ⟨z1,z2,neq,miss⟩:=Finset.card_eq_two.mp c
  obtain ⟨z0,rest⟩:=Finset.card_eq_one.mp d
  have mz0:z0∈Z \ fixedCut:=by rw [rest]; simp
  let a:=unpack z1
  let b:=unpack z2
  let w:=unpack z0
  let ε:=z0 4
  have la:z1=label a:=(label_spec z1).mp (Finset.mem_sdiff.mp (show z1∈fixedCut \ K by rw [miss]; simp)).1
  have lb:z2=label b:=(label_spec z2).mp (Finset.mem_sdiff.mp (show z2∈fixedCut \ K by rw [miss]; simp)).1
  obtain ⟨l0,w0⟩:=outside_singular_coords z0 (sing _ (Finset.mem_sdiff.mp mz0).1) (Finset.mem_sdiff.mp mz0).2
  let D:=a+b
  have nD:D≠0:=fun h=>neq (la.trans ((congrArg label ((add_eq_zero_iff_eq _ _).mp h)).trans lb.symm))
  have evaleq (x:Word 6):eval Z x+(cutPair z1 x).val+(cutPair z2 x).val=eval fixedCut x+(cutPair z0 x).val:=by
    have t:=missing_sum K s x
    have p:=split_eval Z x
    change _+eval K x=_ at p
    rw [miss,show eval ({z1,z2}:Finset (Word 6)) x=(cutPair z1 x).val+(cutPair z2 x).val from
      Finset.sum_pair neq] at t
    rw [rest,show eval ({z0}:Finset (Word 6)) x=(cutPair z0 x).val from Finset.sum_singleton _ _] at p
    omega
  have odd (y:Word 4) (ny:y≠0) (sy:ell4 y=0) (ort:ellPair w y=0):ellPair D y=1:=by
    apply (Binary60.Low.bitCases _).resolve_left
    intro eq
    have eq':ellPair a y=ellPair b y:=
      (by decide : ∀ a b:F,a+b=0→a=b) _ _ ((ell_pair_add a b y).symm.trans eq)
    let i:F:=1+ellPair a y
    let x:=inside y i
    have h:ellPair a y+i=1:=(by decide : ∀ a:F,a+(1+a)=1) _
    have v0:cutPair z0 x=0:=by rw [l0,inside_inside]; exact ort
    have v1:cutPair z1 x=1:=by rw [la,inside_eval]; exact h
    have v2:cutPair z2 x=1:=by rw [lb,inside_eval,←eq']; exact h
    have t:=evaleq x
    rw [v0,v1,v2,ZMod.val_one,ZMod.val_zero,inside_count y ny i] at t
    have l:=bounds x (inside_ne y ny i)
    rw [inside_sing,sy,ZMod.val_zero] at l
    omega
  have cross:ellPair w D=1:=(ell_pair_sym _ _).trans (frame_forces w D w0 odd)
  have supply:∀ d:Word 4,d≠0→(Finset.univ.filter (fun w:Word 4=>ell4 w=0 ∧ ell4 (w+d)=0)).Nonempty:=by decide +kernel
  obtain ⟨y,my⟩:=supply D nD
  obtain ⟨h0,h1⟩:ell4 y=0 ∧ ell4 (y+D)=0:=(Finset.mem_filter.mp my).2
  have comp (t:Word 4) (ht:ell4 t=0) (ht':ell4 (t+D)=0):
      cutPair z0 (outsideWord (t+a))=1:=by
    let x:=outsideWord (t+a)
    have va:cutPair z1 x=1:=by
      change cutPair z1 (outsideWord (t+a))=1
      rw [la,outside_eval,show a+(t+a)=t by
        rw [add_comm a (t+a),add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero],ht,add_zero]
    have vb:cutPair z2 x=1:=by
      change cutPair z2 (outsideWord (t+a))=1
      rw [lb,outside_eval,show b+(t+a)=t+D by dsimp only [D]; abel,ht',add_zero]
    have h:=evaleq x
    rw [va,vb,ZMod.val_one,outside_count] at h
    have qx:q4Model x=1:=nonsing_outside _
    have nz:x≠0:=by intro eq; rw [eq,show q4Model 0=0 by decide] at qx; exact zero_ne_one qx
    have l:=bounds x nz
    rw [qx,ZMod.val_one] at l
    rcases Binary60.Low.bitCases (cutPair z0 x) with q|q
    · rw [q,ZMod.val_zero] at h
      omega
    · exact q
  have at1:=comp y h0 h1
  have at2:=comp (y+D) h1 (by rw [add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,add_zero]; exact h0)
  rw [l0,inside_outside] at at1 at2
  have r:ellPair w (y+D+a)=ellPair w (y+a)+1:=by
    rw [show y+D+a=(y+a)+D by abel,ell_pair_sym w ((y+a)+D),ell_pair_add,
      ell_pair_sym (y+a) w,ell_pair_sym D w,cross]
  rw [r] at at2
  exact (by decide : ∀ a b:F,a+b=1→a+1+b=1→False) _ _ at1 at2

theorem late_cap_on_singular (C:BinaryCode 57) (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44)
    (u:Word 6) (nu:u≠0) (qu:D.qBase u=0) :
    (D.nConst=13→D.aConst u≤12) ∧ (D.nConst=15→D.aConst u≤13) := by
  obtain ⟨Z,n,s,a,b⟩:=actual_marks C D hk hd ev hi br hr empty u nu qu
  have l:=D.a_le u
  constructor
  · intro m
    by_contra! h
    have j:D.aConst u=13:=by omega
    have t (x:Word 6) (nz:x≠0):6≤(eval Z x:ℤ)+2*(q4Model x).val:=by have z:=b x nz; rw [m] at z; exact z
    exact full_thirteen_cut Z (n.trans m) s (a.trans j) t
  · intro m
    by_contra! h
    rcases (show D.aConst u=14 ∨ D.aConst u=15 by omega) with k|k
    · have t (x:Word 6) (nz:x≠0):7≤(eval Z x:ℤ)+2*(q4Model x).val:=by have z:=b x nz; rw [m] at z; exact z
      exact fourteen_cut Z (n.trans m) s (a.trans k) t
    · exact LocalPrices.Fifteen36.no_full_fifteen_cut D hk hd ev hf hi br hr empty m top u nu qu k
end Binary57.CutGeometry
