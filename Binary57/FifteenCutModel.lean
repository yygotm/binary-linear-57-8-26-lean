import Binary57.CutMassModel
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem elliptic_cut_sixteen (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (u:Word 6) (nu:u≠0) (qu:D.qBase u=0) : (D.outside u).card=16 := by
  have h:=D.outside_fourier hk ev hr (Or.inr br) u 0
  have n:delta C≠144:=by omega
  simp only [pk,pq,map_zero,LinearMap.zero_apply,show sign (0:F)=1 by decide,
    Finset.sum_const,nsmul_eq_mul,mul_one,ite_true,zero_add,if_neg nu,if_neg n,
    show D.qBase 0=0 by simp [qBase,halfBit],qu,sub_self,mul_zero,sub_zero,add_zero] at h
  omega

theorem fifteen_cut_marks (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=15) (u:Word 6) (nu:u≠0) (qu:D.qBase u=0)
    (a:D.aConst u=15):
    ∃ s∈D.outside u,∀ p,D.planeMarkMass p=(if p∈D.outside u then 1 else 0) -
      (if p=s then 1 else 0) := by
   
  let Z:=(D.group 0).image D.frequency
  have t (i:Fin 57) (mi:i∈D.group 0):marked C i:=
    (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ mi)).2
  have inj:Set.InjOn D.frequency (D.group 0:Finset _):=fun x a y b e=>D.frequency_inj hi x y (t x a) (t y b) e
  have count:Z.card=15:=(Finset.card_image_of_injOn inj).trans m
  have mz (i:Fin 57) (mi:i∈D.group 0):D.phase i u=1:=by
    by_contra n
    have zero: D.phase i u=0:=(Binary60.Low.bitCases _).resolve_right n
    have H: ∑ j∈D.group 0,(D.phase j u).val ≤ (D.group 0).card-1:=by
      have r:=Finset.sum_erase_add (s:=D.group 0) (fun j=>(D.phase j u).val) mi
      rw [zero,ZMod.val_zero,add_zero] at r
      have h:=Finset.sum_le_sum (s:=(D.group 0).erase i)
        (fun j _=>Nat.le_of_lt_succ (D.phase j u).val_lt)
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem mi,r] at h
      exact h
    change D.aConst u≤D.nConst-1 at H
    omega
  have sub:Z⊆D.outside u:=by
    intro z hz
    obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp hz
    have sym (x y:Word 6):D.quotientPair x y=D.quotientPair y x:=dot_comm _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    constructor
    · rcases Binary60.Low.bitCases (D.qBase (D.frequency i)) with ok|bad
      · exact ok
      · have eq:=D.mark_singular hk ev br hi hr empty (D.frequency i) bad
        have p:=D.mark_mass_indicator hi hr (D.frequency i)
        rw [if_pos (Finset.mem_image.mpr ⟨i,mi,rfl⟩)] at p
        omega
    · rw [sym,←D.phase_frequency i (t i mi)]
      exact mz i mi
  have card:(D.outside u \ Z).card=1:=by
    rw [Finset.card_sdiff_of_subset sub,D.elliptic_cut_sixteen hk ev br hr u nu qu,count]
  obtain ⟨s,sole⟩:=Finset.card_eq_one.mp card
  have mem:s∈D.outside u \ Z:=by rw [sole]; simp
  have sm:Z=D.outside u \ {s}:=by
    ext p; rw [Finset.mem_sdiff,Finset.mem_singleton]
    constructor
    · intro pz; exact ⟨sub pz,fun e=>(Finset.mem_sdiff.mp mem).2 (e ▸ pz)⟩
    · rintro ⟨out,n⟩
      by_contra not
      have ma:p∈D.outside u \ Z:=Finset.mem_sdiff.mpr ⟨out,not⟩
      rw [sole,Finset.mem_singleton] at ma
      exact n ma
  refine ⟨s,(Finset.mem_sdiff.mp mem).1,fun p=>?_⟩
  have rule:=D.mark_mass_indicator hi hr p
  change D.planeMarkMass p=(if p∈Z then 1 else 0) at rule
  simp only [rule,sm,Finset.mem_sdiff,Finset.mem_singleton]
  by_cases ps:p=s
  · subst p; simp [(Finset.mem_sdiff.mp mem).1]
  · by_cases b:p∈D.outside u <;> simp [ps,b]

theorem fifteen_cut_coordinates (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (u s:Word 6) (nu:u≠0) (qu:D.qBase u=0)
    (ms:s∈D.outside u) :
    ∃ e:Word 6≃ₗ[F] Word 6,e (cutU 7)=u ∧ e (cutS 7)=s ∧ ∀ x,D.qBase (e x)=q4Model x := by
  obtain ⟨j,law⟩:=D.model_coordinates hk ev hr true br
  let A:PlaneMap D true:=⟨j,law⟩
  let a:=j.symm u
  let b:=j.symm s
  have ua:j a=u:=j.apply_symm_apply _
  have sb:j b=s:=j.apply_symm_apply _
  have bs: D.qBase s=0 ∧ D.quotientPair u s=1:=(Finset.mem_filter.mp ms).2
  have va:Q a=0:=(law a).symm.trans (by rw [ua]; exact qu)
  have vb:Q b=0:=(law b).symm.trans (by rw [sb]; exact bs.1)
  have p:P a b=1:=(A.polar ev a b).symm.trans (by rw [ua,sb]; exact (dot_comm _ _).trans bs.2)
  have az:a≠0:=fun z=>nu (by rw [←ua,z,map_zero])
  have bz:b≠0:=by
    intro z
    rw [z,(by decide +kernel : ∀ x:V,P x 0=0)] at p
    exact zero_ne_one p
  have ab:a≠b:=by
    intro z
    rw [z,(by decide +kernel : ∀ x:V,P x x=0)] at p
    exact zero_ne_one p
  obtain ⟨f,fa,fb,no⟩:=pair2 a b az bz ab va vb p
  refine ⟨modelFifteen.trans (f.symm.trans j),?_,?_,?_⟩
  · change j (f.symm (modelFifteen (pt 16)))=u
    rw [q15_model_pins.1,←fa,f.symm_apply_apply,ua]
  · change j (f.symm (modelFifteen (pt 32)))=s
    rw [q15_model_pins.2,←fb,f.symm_apply_apply,sb]
  · intro x
    change D.qBase (j (f.symm (modelFifteen x)))=_
    rw [law]
    change Q (f.symm (modelFifteen x))=_
    rw [←no (f.symm (modelFifteen x)),f.apply_symm_apply,q15_map]

theorem fifteen_cut_model (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (m:D.nConst=15) (u:Word 6) (nu:u≠0) (qu:D.qBase u=0)
    (a:D.aConst u=15):
    ∃ M:MassModel D (cutMass 7), M.coord (cutU 7)=u ∧ ∀ x,D.qBase (M.coord x)=q4Model x := by
  obtain ⟨s,ms,t⟩:=D.fifteen_cut_marks hk ev hf hi br hr empty m u nu qu a
  obtain ⟨e,eu,es,law⟩:=D.fifteen_cut_coordinates hk ev br hr u s nu qu ms
  have B:=D.cutPair_transport ev e law
  have cell (z:Word 6):D.planeMarkMass (e z)=cutMarks 7 z:=by
    have t':D.planeMarkMass (e z)=(if e z∈D.outside u then 1 else 0)-(if e z=s then 1 else 0):=t (e z)
    simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and,law,←eu,B,←es,e.injective.eq_iff] at t'
    simpa [cutMarks,eps,atom] using t'
  have shift (x:Word 6):(D.aConst (e x):ℤ)=∑ z:Word 6,cutMarks 7 z*(cutPair z x).val := by
    have h0:=D.mark_eval hr (e x)
    rw [multEval,←Equiv.sum_comp e.toEquiv] at h0
    change (∑ z:Word 6,D.planeMarkMass (e z)*(D.quotientPair (e z) (e x)).val)=_ at h0
    simp only [cell,B] at h0
    exact h0.symm
  refine ⟨⟨e,?_⟩,eu,law⟩
  intro x nx
  have h0:=D.heights_plane hk ev (by omega) (e x)
  rw [law,m,shift] at h0
  change 2*D.layerMass (e x)=_ at h0
  simp only [cutMass,if_neg nx]
  omega
end Binary57.Chart
