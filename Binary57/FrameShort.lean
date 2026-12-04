import Binary57.FrameEdges
import Binary57.FramePlotkin
import Binary57.ShortPeriods
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem three_vertices {i j : Fin 5} (hne : i≠j) :
    ∃ k l t : Fin 5,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ t≠i ∧ t≠j ∧
      (A.pt k).val+(A.pt l).val+(A.pt t).val=(A.pt i).val+(A.pt j).val := by
  obtain ⟨k,l,t,hk,hk',hl,hl',ht,ht',eq⟩ :=
    (by decide +kernel : ∀ i j : Fin 5,i≠j → ∃ k l t : Fin 5,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ t≠i ∧ t≠j ∧
      face k+face l+face t=face i+face j) i j hne
  exact ⟨k,l,t,hk,hk',hl,hl',ht,ht',A.eval_inj (by simpa only [map_add,A.at_point] using eq)⟩

include A in
theorem nonempty_shortening (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=96)
    {b : ℕ} (m : (D.group 0).card=2*b+1) (bb : b≤1) : False := by
  obtain ⟨p,hp,i,j,ne,prof,cnt,other⟩ := A.low_edge hi hk hd ev hf ell m bb
  let z := (A.pt i).val+(A.pt j).val
  have q0 (i : Fin 5) := (Finset.mem_filter.mp (Finset.mem_erase.mp (A.pt i).property).2).2
  have one : D.q z=1 := by
    simp [z,D.q_add ev,q0,A.B,face,ne]
  have zn : z≠0 := by intro e; rw [e,D.q_zero] at one; exact zero_ne_one one
  have wt_u (s : Word 4) (e : D.constCount s=b) : ∑ u,(wt (D.word s u).val:ℤ)=448 := by
    rw [D.fibre_sum,m,e]; omega
  have const (k : Fin 5) (ki : k≠i) (kj : k≠j) (u : Word 4) : wt (D.word (A.pt k).val u).val=28 := by
    have low (v : Word 4) : (28:ℤ)≤wt (D.word (A.pt k).val v).val := by
      exact_mod_cast D.singular_low hk hd ev ell (q0 k)
        (fun e => (Finset.mem_erase.mp (A.pt k).property).1 (congrArg Prod.fst e))
    have sum := wt_u _ (other k ki kj)
    have eq : (∑ _v : Word 4,(28:ℤ))=∑ v,(wt (D.word (A.pt k).val v).val:ℤ) := by
      rw [sum]; simp [show Fintype.card (Word 4)=16 by decide]
    exact_mod_cast ((Finset.sum_eq_sum_iff_of_le (fun x _ => low x)).mp eq u (Finset.mem_univ _)).symm
  let f := lincol C p
  let K := f.ker.map C.subtype
  have fnz : f≠0 := by intro e; apply hf p; ext x; exact DFunLike.congr_fun e x
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero fnz
  have kdim : rank K=7 := by
    have iso := (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq
    change Module.finrank F C=8 at hk
    change Module.finrank F f.ker=Module.finrank F K at iso
    change Module.finrank F K=7; omega
  have kd : HasMinDistanceAtLeast K 26 := by rintro _ ⟨x,_,rfl⟩; exact hd _ x.property
  have ke (x : K) : 2∣wt x.val := by rcases x with ⟨_,y,_,rfl⟩; exact ev y
  have len : effective K≤56 := by
    have e := effective_away (C:=K) {p} (by
      rintro ⟨_,y,hy,rfl⟩ i h; obtain rfl := Finset.mem_singleton.mp h; exact hy)
    simp only [Finset.card_singleton] at e; omega
  have phase (t u : Word 4) : (D.word t u).val p=D.quotientPair z t := by
    rw [D.eval,(Finset.mem_filter.mp hp).2]; simp [A.phase_edge prof,z]
  have off (u : Word 4) : (D.word z u).val p=0 := by
    rw [phase]; change dot (D.sectionL z).val (D.sectionL z).val=0
    have h := halfBit_add ev (D.sectionL z) (D.sectionL z)
    have zz : D.sectionL z+D.sectionL z=0 := Subtype.ext (funext fun i => (by decide : ∀ a : F,a+a=0) _)
    rw [zz,CharTwo.add_self_eq_zero,zero_add] at h
    simpa [halfBit] using h.symm
  let cw (u : Word 4) : K := ⟨(D.word z u).val,D.word z u,off u,rfl⟩
  have split (t u : Word 4) : D.word t u=D.sectionL t+D.word 0 u := by
    have e := map_add D.coords (t,(0:Word 4)) ((0:Word 4),u)
    change D.coords (t,u)=D.coords (t,0)+D.coords (0,u)
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using e
  have root (u : Word 4) : cw u∈radical K := by
    rintro ⟨_,y,hy,rfl⟩
    obtain ⟨⟨t,v⟩,rfl⟩ := D.coords.surjective y
    change dot (D.word t v).val (D.word z u).val=0
    have rt (a : C) (v : Word 4) : dot a.val (D.word 0 v).val=0 := D.root v a
    rw [split t v,split z u,Submodule.coe_add,Submodule.coe_add,dot_add_left,dot_add_right,
      dot_add_right,rt _ u,rt _ u,add_zero,add_zero,dot_comm (D.word 0 v).val,
      rt _ v,add_zero]
    exact (phase t v).symm.trans hy
  have H (u : Word 4) : 4*D.fibreH z u=(wt (cw u).val:ℤ)-26 := by
    have e := D.fibre_height hk ev ell z u; rw [one,show (1:F).val=1 by decide] at e; change 4*D.fibreH z u=(wt (D.word z u).val:ℤ)-26; omega
  have nonnegative (u : Word 4) : 0≤D.fibreH z u :=
    (D.height_bounds_frame hk hd ev ell (weight_le_fortyeight hk hd hf hi ev)
      (fun h => zn (congrArg Prod.fst h))).1
  have notBig (u : Word 4) : D.fibreH z u≠2 ∧ D.fibreH z u≠4 ∧ D.fibreH z u≠8 := by
    have := short_root_not_big kdim kd ke len (cw u) (root u)
    have := H u
    have limit := weight_le_fortyeight hk hd hf hi ev (D.word z u)
    change wt (cw u).val≤48 at limit; omega
  obtain ⟨k,l,t,ka,kb,la,lb,ta,tb,eq⟩ := A.three_vertices ne
  have all : ∀ s∈[(A.pt k).val,(A.pt l).val,(A.pt t).val],∀ u,wt (D.word s u).val=28 := by
    intro s hs; simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact const k ka kb
    · exact const l la lb
    · exact const t ta tb
  have sum : ∑ u,D.fibreH z u=8 := by
    rw [D.height_sum_frame hk ev ell,one,show (1:F).val=1 by decide,m,cnt]; push_cast; ring
  have eight := D.eight_level hk ev ell all (eq.symm ▸ sum) (eq.symm ▸ nonnegative) (eq.symm ▸ notBig)
  rw [eq] at eight
  let S := Finset.univ.filter (fun u => D.fibreH z u=1)
  have weight (u) (hu : u∈S) : wt (cw u).val=30 := by
    have := (Finset.mem_filter.mp hu).2; have := H u; omega
  apply nine_short_words S (fun u => (cw u).val) p eight.2 (fun u _ => off u) weight
  intro u hu v hv neuv
  have periodic := short_root_period kdim kd ke len (cw v) (root v) (weight v hv) (cw u)
  have w := weight u hu
  have bit : heightParity (cw u).val=1 := by unfold heightParity height halfBit; change hammingNorm (cw u).val=30 at w; rw [w]; decide
  rw [bit] at periodic
  have nz : (cw u).val+(cw v).val≠0 := by
    intro e
    have same : (cw u).val=(cw v).val := funext fun i =>
      (by decide : ∀ a b : F,a+b=0 → a=b) _ _ (congrFun e i)
    exact neuv (congrArg Prod.snd (D.coords.injective (show D.word z u=D.word z v from Subtype.ext same)))
  have lo := kd _ (cw u+cw v).property nz
  have s : D.word z u+D.word z v=D.word 0 (u+v) := by
    have e := map_add D.coords (z,u) (z,v)
    have zz : z+z=0 := by ext i; exact (by decide : ∀ a : F,a+a=0) _
    exact e.symm.trans (by simp [Chart.word,Prod.mk_add_mk,zz])
  have qzero : halfBit (cw u+cw v).val=0 := by
    change halfBit (D.word z u+D.word z v).val=0; rw [s,D.q_fibre hk ev ell,D.q_zero]
  have div := (ZMod.natCast_eq_zero_iff _ 2).mp qzero
  have Par := ke (cw u+cw v)
  change 2∣hammingNorm (cw u+cw v).val/2 at div
  change 2∣hammingNorm (cw u+cw v).val at Par
  change 26≤hammingNorm (cw u+cw v).val at lo
  change 32≤hammingNorm (cw u+cw v).val; by_contra! small
  have e : hammingNorm (cw u+cw v).val=28 := by omega
  unfold heightParity height halfBit at periodic; rw [e] at periodic; exact (by decide : ((0:ℤ):F)≠1) periodic

end Binary57.FiveFrame
