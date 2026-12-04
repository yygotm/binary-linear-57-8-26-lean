import Binary57.FifteenCutModel
import Binary57.NineTwoCut
namespace Binary57.CutGeometry
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def ell4 (x:Word 4):F:=
  x 0+x 1+x 2+x 3+x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3
def ellPair (x y:Word 4):F:=ell4 (x+y)+ell4 x+ell4 y
def pack (w:Word 4) (a b:F):Word 6:=![w 0,w 1,w 2,w 3,a,b]
def unpack (x:Word 6):Word 4:=![x 0,x 1,x 2,x 3]
def label (w:Word 4):Word 6:=pack w (ell4 w) 1
def outsideWord (x:Word 4):Word 6:=pack x (1+ell4 x) 1
def axis : Word 6:=cutU 7
def inside (w:Word 4) (a:F):Word 6:=pack w a 0
def fixedCut : Finset (Word 6) := Finset.univ.filter fun x=>q4Model x=0 ∧ cutPair axis x=1
noncomputable def eval (Z:Finset (Word 6)) (x:Word 6):ℕ:=∑ z∈Z,(cutPair z x).val

theorem label_spec : ∀ z:Word 6,z∈fixedCut ↔ z=label (unpack z) :=by decide +kernel
theorem label_injective : Function.Injective label :=by
  have r:∀ x:Word 4,unpack (label x)=x:=by decide
  exact fun x y h=>(r x).symm.trans ((congrArg unpack h).trans (r y))
theorem label_mem (w:Word 4):label w∈fixedCut:=(label_spec _).mpr (congrArg label
  ((by decide : ∀ x:Word 4,unpack (label x)=x) w).symm)
theorem label_sum (f:Word 6→ℕ) :
    (∑ z∈fixedCut,f z)=∑ w:Word 4,f (label w) := by
  have set:fixedCut=(Finset.univ:Finset (Word 4)).image label:=by
    ext z
    constructor
    · intro m; exact Finset.mem_image.mpr ⟨unpack z,Finset.mem_univ _,((label_spec _).mp m).symm⟩
    · intro m; obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp m; exact label_mem w
  rw [set,Finset.sum_image label_injective.injOn]

theorem fixedCut_card : fixedCut.card=16:=by decide +kernel
theorem nonsing_outside : ∀ t:Word 4,q4Model (outsideWord t)=1:=by decide
theorem inside_sing : ∀ w:Word 4,∀ i:F, q4Model (inside w i)=ell4 w:=by decide
theorem inside_ne : ∀ w:Word 4,w≠0→∀ i:F,inside w i≠0:=by decide
theorem inside_eval : ∀ x y:Word 4,∀ i:F,cutPair (label x) (inside y i)=ellPair x y+i:=by decide +kernel
theorem outside_eval : ∀ x y:Word 4,cutPair (label x) (outsideWord y)=1+ell4 (x+y):=by decide +kernel
theorem outside_count : ∀ x:Word 4,eval fixedCut (outsideWord x)=6:=by decide +kernel
theorem inside_count : ∀ x:Word 4,x≠0→∀ i:F,eval fixedCut (inside x i)=8:=by decide +kernel

theorem cut_eval (Z:Finset (Word 6)):
    eval Z axis = (Z∩fixedCut).card ∨ ∃ x∈Z,q4Model x=1 := by
  by_cases b:∀ x∈Z,q4Model x=0
  · left
    have eq (x:Word 6) (hx:x∈Z):(cutPair x axis).val=if x∈fixedCut then 1 else 0 := by
      have sym:cutPair axis x=cutPair x axis:=by unfold cutPair; rw [add_comm axis x]; ring
      simp only [fixedCut,Finset.mem_filter,Finset.mem_univ,true_and,b x hx,true_and,sym]
      exact (by decide : ∀ x:F,x.val=(if x=1 then 1 else 0)) _
    unfold eval
    rw [Finset.sum_congr rfl eq,←Finset.card_filter]
    congr 1
  · right; push_neg at b
    obtain ⟨x,hx,q⟩:=b
    exact ⟨x,hx,(Binary60.Low.bitCases _).resolve_left q⟩

theorem actual_marks (C:BinaryCode 57) (D:Chart C 6 2)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (u:Word 6) (nu:u≠0) (qu:D.qBase u=0):
    ∃ Z:Finset (Word 6), Z.card=D.nConst ∧ (∀ x∈Z,q4Model x=0) ∧ eval Z axis=D.aConst u ∧
      ∀ x≠0,((D.nConst:ℤ)-1)/2≤(eval Z x:ℤ)+2*(q4Model x).val := by
  have n:=D.elliptic_cut_sixteen hk ev br hr u nu qu
  obtain ⟨s,ms⟩:=Finset.card_pos.mp (show 0<(D.outside u).card by omega)
  obtain ⟨E,eu,es,q⟩:=D.fifteen_cut_coordinates hk ev br hr u s nu qu ms
  let f:=E.symm ∘ D.frequency
  let Z:=(D.group 0).image f
  have tt (i:Fin 57) (mi:i∈D.group 0):marked C i:=
    (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ mi)).2
  have inj:Set.InjOn f (D.group 0:Set (Fin 57)):=fun x hx y hy e=>
    D.frequency_inj hi x y (tt x hx) (tt y hy) (E.symm.injective e)
  have atZ (x:Word 6):eval Z x=D.aConst (E x) := by
    unfold eval
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro i mi
    have e:E (f i)=D.frequency i:=E.apply_symm_apply _
    rw [←D.cutPair_transport ev E q,e,←D.phase_frequency i (tt i mi)]
  refine ⟨Z,Finset.card_image_of_injOn inj,?_,?_,?_⟩
  · intro x mx
    obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp mx
    rcases Binary60.Low.bitCases (q4Model (f i)) with b|b
    · exact b
    · have w:D.qBase (D.frequency i)=1:=(E.apply_symm_apply (D.frequency i)) ▸ (q (f i)).trans b
      have l:=D.mark_singular hk ev br hi hr empty (D.frequency i) w
      have r:=D.mark_mass_indicator hi hr (D.frequency i)
      rw [if_pos (Finset.mem_image.mpr ⟨i,mi,rfl⟩)] at r
      omega
  · rw [atZ,show E axis=u from eu]
  · intro x nx
    have non:E x≠0:=E.map_ne_zero_iff.mpr nx
    have v:=D.heights_plane hk ev (by omega) (E x)
    have a:=Finset.sum_nonneg (s:=Finset.univ) (fun r _=>
      height_nonneg_word hd ev (D.word (E x) r) (fun e=>non (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
    change 0≤∑ r:Word 2,D.ht (E x) r at a
    rw [←atZ,q] at v
    omega
end Binary57.CutGeometry
