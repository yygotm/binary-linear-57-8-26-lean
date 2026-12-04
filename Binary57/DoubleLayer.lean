import Binary57.DoubleParity
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

 

structure Layer (d : V) where
  l : V
  c : F
  T : V → ℤ
  nn : ∀ x,0≤T x
  total : ∑ x,T x=10
  parity : ∀ x,(T x:F)=bitValue d l c x
  inner : ∀ ξ : V,ξ≠0 → dot d ξ=0 → walsh T ξ=2 ∨ walsh T ξ= -6 ∨ walsh T ξ=10
  outer : ∀ ξ : V,dot d ξ≠0 → walsh T ξ=0 ∨ walsh T ξ=8 ∨ walsh T ξ= -8

variable {d : V} (D : Layer d)
def Layer.k (x : V) := D.T x/2
def Layer.width := typeWeight d D.l D.c
def Layer.active := Finset.univ.filter (fun ξ : V => dot d ξ≠0 ∧ walsh D.T ξ≠0)
def Layer.Freq := D.active.card

theorem Layer.parts (x : V) : D.T x=smallBit d D.l D.c x+2*D.k x := by
  have e := congrArg ZMod.val (D.parity x)
  have z := ZMod.val_intCast (n:=2) (D.T x)
  rw [e] at z
  dsimp only [smallBit,Layer.k]; omega

theorem Layer.k_nonneg (x : V) : 0≤D.k x := by dsimp [Layer.k]; have := D.nn x; omega

theorem Layer.k_mass (ne : d≠0) : 2*(∑ x,D.k x)=10-(D.width:ℤ) := by
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => D.parts x)
  rw [D.total,Finset.sum_add_distrib,←Finset.mul_sum,parity_mass d D.l ne] at e
  change 2*(∑ x,D.k x)=10-(typeWeight d D.l D.c:ℤ); omega

theorem Layer.transform_parts (ξ : V) : walsh D.T ξ=walsh (smallBit d D.l D.c) ξ+2*walsh D.k ξ := by
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => congrArg (fun z : ℤ => z*sign (dot ξ x)) (D.parts x))
  simpa only [walsh,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum] using eq

theorem Layer.width_cases (ne : d≠0) : (D.width=2 ∧ D.l=0 ∧ D.c=0) ∨
    (D.width=6 ∧ D.l≠0 ∧ dot d D.l=0 ∧ D.c=1) ∨
    (D.width=8 ∧ dot d D.l≠0) ∨ (D.width=10 ∧ D.l≠0 ∧ dot d D.l=0 ∧ D.c=0) := by
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => D.k_nonneg x)
  have h := D.k_mass ne
  by_cases l : D.l=0
  · rcases (by decide : ∀ a : F,a=0 ∨ a=1) D.c with c|c
    · exact Or.inl ⟨by simp [Layer.width,typeWeight,l,c],l,c⟩
    · have eq : D.width=14 := by simp [Layer.width,typeWeight,l,c]
      rw [eq] at h; omega
  · by_cases v : dot d D.l=0
    · rcases (by decide : ∀ a : F,a=0 ∨ a=1) D.c with c|c
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [Layer.width,typeWeight,l,v,c],l,v,c⟩))
      · exact Or.inr (Or.inl ⟨by simp [Layer.width,typeWeight,l,v,c],l,v,c⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [Layer.width,typeWeight,l,v],v⟩))

theorem Layer.nolinear (ne : d≠0) (l : D.l≠0) (inside : dot d D.l=0) :
    D.Freq=0 := by
  have mass := D.k_mass ne
  unfold Layer.width typeWeight at mass
  rw [if_neg l,if_pos inside] at mass
  have bound : ∑ x,D.k x≤2 := by split_ifs at mass <;> norm_num at mass <;> omega
  apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ξ hit
  obtain ⟨dn,wn⟩ := (Finset.mem_filter.mp hit).2
  have xn : ξ≠0 := fun z => dn (by simp [z,dot])
  have ln : ξ≠D.l := fun z => dn (z ▸ inside)
  have wh := transform d D.l ne D.c ξ
  have zero : walsh (smallBit d D.l D.c) ξ=0 := by
    rw [if_neg xn,if_neg ln,inside,show sign 0=1 by decide,
        show sign (dot ξ d)= -1 by rw [dot_comm]; simp [sign,dn]] at wh
    omega
  have q := D.transform_parts ξ; rw [zero] at q
  have h := walsh_bounds D.k D.k_nonneg ξ
  rcases D.outer ξ dn with eq|eq|eq <;> omega

theorem Layer.unique_linear (ne : d≠0) (across : dot d D.l≠0) :
    D.active={D.l} ∧ walsh D.T D.l= -8*sign D.c := by
  have ln : D.l≠0 := fun h => across (by simp [h,dot])
  have m := D.k_mass ne; simp only [Layer.width,typeWeight,if_neg ln,if_neg across,Nat.cast_ofNat] at m
  have signs : sign D.c=1 ∨ sign D.c= -1 := (by decide : ∀ t : F,sign t=1 ∨ sign t= -1) _
  have out (ξ : V) (z : dot d ξ≠0) :
      (ξ=D.l → walsh D.T ξ= -8*sign D.c) ∧ (ξ≠D.l → walsh D.T ξ=0) := by
    have xn : ξ≠0 := fun e => z (by simp [e,dot])
    have wh := transform d D.l ne D.c ξ
    rw [if_neg xn,show sign (dot d D.l)= -1 by simp [sign,across],
      show sign (dot ξ d)= -1 by rw [dot_comm]; simp [sign,z]] at wh
    have bound := walsh_bounds D.k D.k_nonneg ξ
    have eq := D.transform_parts ξ
    have vals := D.outer ξ z
    constructor <;> intro h
    · rw [if_pos h] at wh; rcases signs with v|v <;> rw [v] at wh ⊢ <;> omega
    · rw [if_neg h] at wh; rcases signs with v|v <;> rw [v] at wh <;> omega
  have wl := (out D.l across).1 rfl
  refine ⟨?_,wl⟩
  ext ξ; simp only [Layer.active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨n,w⟩; by_contra no; exact w ((out ξ n).2 no)
  · rintro rfl; refine ⟨across,?_⟩; rcases signs with s|s <;> rw [wl,s] <;> decide

end Binary57.DoublePeak
