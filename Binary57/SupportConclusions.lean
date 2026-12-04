import Binary57.LayerGauss
import Binary57.EllipticLayer
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

noncomputable def supportLayer {n} (C : BinaryCode n) (s : F) :=
  Finset.univ.filter (fun x : C => heightParity x.val=1 ∧ halfBit x.val=s)

theorem layer_card {C : BinaryCode 57} (e : M ≃ₗ[F] C) (s : F) :
    (supp (layerBit e s)).card=(supportLayer C s).card := by
  unfold Binary60.Low.supp supportLayer
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  exact Fintype.card_congr (e.toEquiv.subtypeEquiv (fun x => layer_indicator e s x))

theorem eight_layers {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=0) (s : Bool) :
    10≤(supportLayer C (Cost.fieldBit s)).card ∧
    ((s=false ∧ delta C=120 ∨ s=true ∧ delta C=136) → 12≤(supportLayer C (Cost.fieldBit s)).card) := by
  obtain ⟨e,eq⟩ := coordinates_of_rank (k:=4) (r:=0) hk ev hr
  have forms := (support_model C 4 0 e (model 4 0) ev (even_model 4 0)
    (fun x y => (eq x y).trans (model_dot 4 0 x y).symm) model_weight8 (by decide) rfl).2
  let b := Cost.fieldBit s
  let f := layerBit e b
  have gram : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j) := forms s
  have deg := layer_degree e ev b
  have eqc : (supp f).card=(supportLayer C b).card := layer_card e b
  change 10≤(supportLayer C b).card ∧ _; rw [←eqc]
  have lower := gram8_lower f deg gram
  refine ⟨lower,fun bad => ?_⟩
  have parity := support_even deg (by decide)
  change 2∣(supp f).card at parity
  by_contra! less
  have ten : (supp f).card=10 := by omega
  let Q := codeForm e ev
  have lit (x : M) (hx : x∈supp f) : Q.q x=b := ((layer_indicator e b x).mp (mem_supp.mp hx)).2
  have law (x y : M) : Q.q (x+y)=Q.q x+Q.q y+layerPair x y := by
    change halfBit (e (x+y)).val=halfBit (e x).val+halfBit (e y).val+layerPair x y
    rw [map_add,halfBit_add ev,eq,pair_standard]
  have sign := quadratic_sign f deg gram ten Q.q Q.zero b lit law
  have gauss := Q.gauss_count
  rw [show Q.delta=delta C from delta_coordinates e ev] at gauss
  rcases bad with ⟨sb,count⟩|⟨sb,count⟩
  · have z : b=0 := by rw [show b=Cost.fieldBit s from rfl,sb]; rfl
    have := sign.1 z; rw [count] at gauss; omega
  · have z : b=1 := by rw [show b=Cost.fieldBit s from rfl,sb]; rfl
    have := sign.2 z; rw [count] at gauss; omega

theorem rank6_rad {C : BinaryCode 57} (e : M ≃ₗ[F] C)
    (form : ∀ x y,dot (e x).val (e y).val=stdPair 3 2 x y) (w : M) :
    e w∈radical C ↔ ∀ i : Fin 8,i.val<6 → w i=0 := by
  constructor
  · intro hr i lo
    have val (j : Fin 8) : stdPair 3 2 (Pi.single j 1) w=0 := (form _ _).symm.trans (hr _)
    have get := (by decide +kernel : ∀ i : Fin 8,i.val<6 → ∀ v : M,
      stdPair 3 2 (Pi.single (mate i) 1) v=v i) i lo w
    exact get.symm.trans (val _)
  · intro h y; obtain ⟨u,rfl⟩ := e.surjective y; rw [form]
    change u 0*w 1+u 1*w 0+(u 2*w 3+u 3*w 2+(u 4*w 5+u 5*w 4+0))=0
    rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]; simp

theorem six_layers {C : BinaryCode 57} (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val)
    (hr : Module.finrank F (radical C)=2) (s : Bool) :
    4≤(supportLayer C (Cost.fieldBit s)).card ∧ ((supportLayer C (Cost.fieldBit s)).card=4 →
      ∃ a : C,∀ x : C,x∈supportLayer C (Cost.fieldBit s) ↔ x+a∈radical C) := by
  obtain ⟨e,form⟩ := coordinates_of_rank (k:=3) (r:=2) hk ev hr
  let b := Cost.fieldBit s
  let f := layerBit e b
  have gram : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 3 i j) := (support_model C 3 2 e (model 3 2) ev (even_model 3 2)
    (fun x y => (form x y).trans (model_dot 3 2 x y).symm) model_weight6 (by decide) rfl).2 s
  have eqc : (supp f).card=(supportLayer C b).card := layer_card e b
  have deg := layer_degree e ev b
  refine ⟨eqc ▸ gram6_lower f deg gram,fun size => ?_⟩
  obtain ⟨a,flat⟩ := gram6_plane f deg gram (eqc.trans size)
  refine ⟨e a,fun x => ?_⟩; obtain ⟨u,rfl⟩ := e.surjective x
  have hit : e u∈supportLayer C b ↔ u∈supp f := by
    simp only [supportLayer,Finset.mem_filter,Finset.mem_univ,true_and,mem_supp]
    exact (layer_indicator e b u).symm
  rw [hit,flat,←map_add,rank6_rad e form]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply]
  exact forall_congr' (fun i => imp_congr_right (fun _ => (by decide : ∀ a b:F,a=b ↔ a+b=0) _ _))

theorem rank4_layers {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=96) (s : Bool) :
    8≤(supportLayer C (Cost.fieldBit s)).card := by
  have ca := candidates hk hd ev
  have hr : Module.finrank F (radical C)=4 := by unfold Candidate at ca; omega
  obtain ⟨D⟩ := exists_chart (q:=4) hk hr (by decide)
  obtain ⟨A⟩ := fiveFrame D hk ev ell hr
  have pos : (supportLayer C (Cost.fieldBit s)).Nonempty := by
    cases s with
    | false => refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩; norm_num [heightParity,height,halfBit,Cost.fieldBit]; decide
    | true =>
      obtain ⟨x,q,f⟩ := A.nonsingular_support hk hd ev ell (weight_le_fortyeight hk hd hf hi ev)
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,q⟩⟩
  obtain ⟨e,_,gram⟩ := layer_coordinates hk ev 2 4 (Or.inl ⟨rfl,rfl⟩) hr
  let f := layerBit e (Cost.fieldBit s)
  rw [←layer_card e] at ⊢
  apply rank_four_layer f (layer_degree e ev _) (Finset.card_pos.mp (by rw [layer_card]; exact Finset.card_pos.mpr pos))
  intro i j; exact (gram s i j).trans ((by decide : ∀ i j : Fin 8,Cost.fieldBit (targetGram 2 i j)=0) i j)
end Binary57.Symplectic
