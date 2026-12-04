import Binary57.FrameTransfer
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
namespace Chart
variable {C : BinaryCode 57} (D : Chart C 4 4)
noncomputable def constCount (z : Word 4) : ℕ := ∑ p ∈ D.group 0,(D.phase p z).val

theorem fibre_sum (z : Word 4) :
    (∑ u,(wt (D.word z u).val:ℤ))=456-8*(D.group 0).card+16*D.constCount z := by
  have h := D.weight_char 0 z
  have f (y : F) : sign y=1-2*(y.val:ℤ) := (by decide : ∀ a : F,sign a=1-2*(a.val:ℤ)) _
  have e : D.signedGroup 0 z=((D.group 0).card:ℤ)-2*(D.constCount z:ℤ) := by
    simp only [signedGroup,f,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      mul_one,constCount,Nat.cast_sum]
  simp only [AddMonoidHom.zero_apply,show sign 0=1 by decide,mul_one,ite_true,e] at h
  norm_num1 at h; omega

theorem singular_low (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) {z u : Word 4} (qz : D.q z=0)
    (nz : (z,u)≠0) : 28 ≤ wt (D.word z u).val := by
  have hf := D.q_fibre hk ev ell z u
  rw [qz] at hf
  have dv : 2 ∣ wt (D.word z u).val/2 := (ZMod.natCast_eq_zero_iff _ 2).mp hf
  have ne : D.word z u≠0 := fun e => nz (D.coords.map_eq_zero_iff.mp e)
  have lo := hd _ (D.word z u).property (fun e => ne (Subtype.ext e))
  change 26≤wt (D.word z u).val at lo
  have := ev (D.word z u); omega

theorem constant_bound (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) : (D.group 0).card≤4 := by
  have low (u : Word 4) : (if u=0 then (0:ℤ) else 28)≤wt (D.word 0 u).val := by
    split_ifs with h
    · positivity
    · exact_mod_cast D.singular_low hk hd ev ell D.q_zero (fun e => h (congrArg Prod.snd e))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => low u)
  have set : (Finset.univ.filter fun u : Word 4 => ¬u=0)=Finset.univ.erase 0 := by ext; simp
  rw [D.fibre_sum] at h
  simp [Finset.sum_ite,set,Finset.card_erase_of_mem,show Fintype.card (Word 4)=16 by decide,constCount] at h
  omega

theorem vertex_lower (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (ell : delta C=96) (z : D.framePoints) :
    (D.group 0).card ≤ 1+2*D.constCount z.val := by
  obtain ⟨nz,mem⟩ := Finset.mem_erase.mp z.property
  have qz := (Finset.mem_filter.mp mem).2
  have lo (u : Word 4) : (28:ℤ)≤wt (D.word z.val u).val := by
    exact_mod_cast D.singular_low hk hd ev ell qz (fun e => nz (congrArg Prod.fst e))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => lo u)
  rw [D.fibre_sum] at h
  simp only [Finset.sum_const,Finset.card_univ,show Fintype.card (Word 4)=16 by decide,nsmul_eq_mul] at h
  omega
end Chart

namespace FiveFrame
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem points_sum : ∑ i : Fin 5,(A.pt i).val=0 := by
  apply A.eval_inj; rw [map_sum,map_zero]; simp_rw [A.at_point]
  decide

def profile (p : Fin 57) : Word 5 := fun i => D.phase p (A.pt i).val

theorem edge_profile (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (ell : delta C=96) (p : Fin 57) (hp : p∈D.group 0) :
    ∃ i j : Fin 5,i≠j ∧ A.profile p=face i+face j := by
  have even : A.profile p∈evenFive := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    rw [norm_eq_sum,Nat.cast_sum]
    simp only [profile,ZMod.natCast_zmod_val,← map_sum,A.points_sum,map_zero]
  have eqp (z u : Word 4) : (D.word z u).val p=D.phase p z := by
    rw [D.eval,(Finset.mem_filter.mp hp).2]; simp
  rcases evenFive_decomp _ even with z|⟨j,pj⟩|e
  · exfalso; apply hf p; apply AddMonoidHom.ext
    intro c; obtain ⟨⟨x,u⟩,rfl⟩ := D.coords.surjective c
    change (D.word x u).val p=0
    rw [eqp]
    have h (i : Fin 5) : D.phase p (A.pt i).val=0 := congrFun z i
    rcases A.shape x with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,j,_,rfl,_⟩ <;> simp [h]
  · exfalso; apply A.no_frame_column hk hd ev ell j p
    intro c; obtain ⟨⟨x,u⟩,rfl⟩ := D.coords.surjective c
    change (D.word x u).val p=A.frameL (D.word x u) j
    rw [eqp,A.frame_at]
    have h (i : Fin 5) : D.phase p (A.pt i).val=A.eval (A.pt i).val j := by
      rw [A.at_point]; have e := congrFun pj i
      change D.phase p (A.pt i).val=face j i at e
      simpa [face,eq_comm] using e
    rcases A.shape x with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,k,_,rfl,_⟩ <;> simp [h]
  · exact e

include A in
theorem constant_cases (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (hf : full C) (ell : delta C=96) :
    (D.group 0).card=0 ∨ (D.group 0).card=1 ∨ (D.group 0).card=3 := by
  have profile (p : Fin 57) (hp : p∈D.group 0) : ∑ i : Fin 5,(D.phase p (A.pt i).val).val=2 := by
    obtain ⟨i,j,ne,eq⟩ := A.edge_profile hk hd ev hf ell p hp
    change ∑ i,((A.profile p) i).val=2
    rw [← norm_eq_sum,eq]
    exact (by decide : ∀ i j : Fin 5,i≠j → wt (face i+face j)=2) i j ne
  have total : (∑ i : Fin 5,D.constCount (A.pt i).val)=2*(D.group 0).card := by
    unfold Chart.constCount
    rw [Finset.sum_comm,Finset.sum_congr rfl profile]
    simp [mul_comm]
  have maxm := D.constant_bound hk hd ev ell
  by_contra! no
  have alt : (D.group 0).card=2 ∨ (D.group 0).card=4 := by omega
  rcases alt with m|m
  · have pos (i : Fin 5) : 1≤D.constCount (A.pt i).val := by
      have := D.vertex_lower hk hd ev ell (A.pt i); omega
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pos i)
    rw [total,m] at s; norm_num at s
  · have pos (i : Fin 5) : 2≤D.constCount (A.pt i).val := by
      have := D.vertex_lower hk hd ev ell (A.pt i); omega
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pos i)
    rw [total,m] at s; norm_num at s

end FiveFrame
end Binary57
