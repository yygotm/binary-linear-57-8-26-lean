import Binary57.FlatEnergy
namespace Binary57.DoublePeak
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem mass_one {X : Type*} [Fintype X] [DecidableEq X] (k : X → ℤ)
    (nn : ∀ x,0≤k x) (w : ∑ x,k x=1) : ∃ a,∀ x,k x=atom a x := by
  obtain ⟨a,b,rep⟩ := two_atoms (fun x => 2*k x) (fun x => by have := nn x; omega)
    (by rw [←Finset.mul_sum,w]; decide)
  have same : a=b := by by_contra e; have h := rep a; simp [atom,e] at h; omega
  subst b; exact ⟨a,fun x => by have := rep x; omega⟩

theorem atom_walsh (a ξ : V) : walsh (atom a) ξ=sign (dot ξ a) := by simp [walsh,atom,ite_mul]

 
theorem bit_moments {d : V} (D : Layer d) (ne : d≠0) (roots : ∀ x,D.k x=0 ∨ D.k x=1)
    (disj : ∀ x,D.k x=1 → smallBit d D.l D.c x=0) :
    (∑ x,(D.T x)^2)=20-D.width ∧ (∑ x,(D.T x)^3)=40-3*D.width := by
  have row (x) : (D.T x)^2=smallBit d D.l D.c x+4*D.k x ∧
      (D.T x)^3=smallBit d D.l D.c x+8*D.k x := by
    rw [D.parts]; rcases roots x with z|z
    · rcases (by decide : ∀ a : F,(a.val:ℤ)=0 ∨ (a.val:ℤ)=1) (bitValue d D.l D.c x) with b|b <;>
        change smallBit d D.l D.c x=_ at b <;> rw [z,b] <;> decide
    · rw [disj x z,z]; decide
  have sm (n : Nat) (k : ℤ) (eq : ∀ x,(D.T x)^n=smallBit d D.l D.c x+k*D.k x) :
      (∑ x,(D.T x)^n)=D.width+k*(∑ x,D.k x) := by
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,parity_mass d D.l ne]; rfl
  have s := D.k_mass ne
  rw [sm 2 4 (fun x => (row x).1),sm 3 8 (fun x => (row x).2)]; omega

theorem endpoint_kernel : ∀ d : V,d≠0 → ∀ a : V,
    (∀ ξ : V,ξ≠0 → dot d ξ=0 → dot ξ a=0) → a=0 ∨ a=d := by
  intro d nd a h
  by_contra! no
  obtain ⟨ξ,nz,k,sep⟩ := (by decide +kernel : ∀ d a : V,d≠0 → a≠0 → a≠d →
    ∃ ξ : V,ξ≠0 ∧ dot d ξ=0 ∧ dot ξ a≠0) d a nd no.1 no.2
  exact sep (h ξ nz k)

theorem Layer.root_eight {d : V} (D : Layer d) (ne : d≠0) (w : D.width=8) :
    (∀ x,D.k x=0 ∨ D.k x=1) ∧ (∀ x,D.k x=1 → smallBit d D.l D.c x=0) := by
  have dl : dot d D.l≠0 := by rcases D.width_cases ne with h|h|h|h <;> simp_all
  have lz : D.l≠0 := fun h => dl (by simp [h,dot])
  have n := D.k_mass ne; rw [w] at n
  obtain ⟨a,point⟩ := mass_one D.k D.k_nonneg (by omega)
  have ak (ξ) : walsh D.k ξ=sign (dot ξ a) := by rw [funext point,atom_walsh]
  have pin : a=0 ∨ a=d := by
    apply endpoint_kernel d ne a; intro ξ xn dn
    have ln : ξ≠D.l := fun e => dl (e ▸ dn)
    have wh := transform d D.l ne D.c ξ
    rw [if_neg xn,if_neg ln,show sign (dot d D.l)= -1 by simp [sign,dl],
      show sign (dot ξ d)=1 by rw [dot_comm,dn]; decide] at wh
    have inside := D.inner ξ xn dn; have tr := D.transform_parts ξ; rw [ak] at tr
    by_contra no; simp [sign,no] at tr; omega
  have sig := (D.unique_linear ne dl).2
  have h := transform d D.l ne D.c D.l
  rw [if_neg lz,if_pos rfl,show sign (dot d D.l)= -1 by simp [sign,dl],
    show sign (dot D.l d)= -1 by rw [dot_comm]; simp [sign,dl]] at h
  have tr := D.transform_parts D.l; rw [sig,ak] at tr
  have b (x) : smallBit d D.l D.c x=0 ∨ smallBit d D.l D.c x=1 := by
    exact (by decide : ∀ v : F,(v.val:ℤ)=0 ∨ (v.val:ℤ)=1) _
  refine ⟨fun x => by rw [point,atom]; split <;> simp,fun x k => ?_⟩
  have xa : x=a := by by_contra n; simp [point,atom,n] at k
  subst x
  rcases pin with z|z
  · subst a
    have c : D.c=1 := by
      rcases (by decide : ∀ c : F,c=0 ∨ c=1) D.c with c|c
      · rw [c,show sign 0=1 by decide] at h tr
        rw [show dot D.l 0=0 by simp [dot],show sign 0=1 by decide] at tr; omega
      · exact c
    rw [c]; simp [smallBit,bitValue,spike,atom,ne,Ne.symm ne,dot] <;> decide
  · subst a
    have c : D.c=0 := by
      rcases (by decide : ∀ c : F,c=0 ∨ c=1) D.c with c|c
      · exact c
      · rw [c,show sign 1= -1 by decide] at h tr
        rw [show sign (dot D.l d)= -1 by rw [dot_comm]; simp [sign,dl]] at tr; omega
    have one := (by decide : ∀ t : F,t≠0 → t=1) _ dl
    simp [smallBit,bitValue,spike,atom,ne,c,one,CharTwo.add_self_eq_zero]

theorem Layer.root_six {d : V} (D : Layer d) (ne : d≠0) (w : D.width=6)
    (strong : ∀ ξ : V,ξ≠0 → dot d ξ=0 → walsh D.T ξ≠10) :
    (∀ x,D.k x=0 ∨ D.k x=1) ∧ (∀ x,D.k x=1 → smallBit d D.l D.c x=0) := by
  obtain ⟨ln,dl,c⟩ : D.l≠0 ∧ dot d D.l=0 ∧ D.c=1 := by rcases D.width_cases ne with h|h|h|h <;> simp_all
  have m := D.k_mass ne; rw [w] at m
  obtain ⟨a,b,rep⟩ := two_atoms D.k D.k_nonneg (by omega)
  have wk (ξ) : walsh D.k ξ=sign (dot ξ a)+sign (dot ξ b) := by simp [walsh,rep,atom,add_mul,Finset.sum_add_distrib,ite_mul]
  obtain ⟨ξ,dn⟩ := (by decide +kernel : ∀ d : V,d≠0 → ∃ ξ : V,dot d ξ≠0) d ne
  have none := D.nolinear ne ln dl
  have nt : walsh D.T ξ=0 := by
    by_contra nz; have mem : ξ∈D.active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dn,nz⟩
    have empty := Finset.card_eq_zero.mp none
    change D.active=∅ at empty; rw [empty] at mem; exact Finset.notMem_empty _ mem
  have v := transform d D.l ne D.c ξ
  have xn : ξ≠0 := fun e => dn (by simp [e,dot]); have nl : ξ≠D.l := fun e => dn (e ▸ dl)
  rw [if_neg xn,if_neg nl,dl,show sign 0=1 by decide,show sign (dot ξ d)= -1 by rw [dot_comm]; simp [sign,dn]] at v
  have p := D.transform_parts ξ; rw [wk,nt] at p
  have ab : a≠b := by
    rintro rfl; rcases (by decide : ∀ v : F,sign v=1 ∨ sign v= -1) (dot ξ a) with s|s <;> rw [s] at p <;> omega
  have h := transform d D.l ne D.c D.l
  rw [if_neg ln,if_pos rfl,show sign D.c= -1 by rw [c]; decide,dl,show dot D.l d=0 by rw [dot_comm]; exact dl,show sign 0=1 by decide] at h
  have tr := D.transform_parts D.l; rw [wk] at tr
  have spec := D.inner D.l ln dl; have excl := strong D.l ln dl
  have signs (x : V) := (by decide : ∀ t : F,sign t=1 ∨ sign t= -1) (dot D.l x)
  have sa : sign (dot D.l a)= -1 ∧ sign (dot D.l b)= -1 := by rcases signs a with e|e <;> rcases signs b with f|f <;> omega
  have bit0 (x : V) (s : sign (dot D.l x)= -1) : smallBit d D.l D.c x=0 := by
    have ax : dot x D.l=1 := by rw [dot_comm]; exact (by decide : ∀ t : F,sign t= -1 → t=1) _ s
    have nz : x≠0 := fun e => zero_ne_one ((show dot x D.l=0 by simp [e,dot]).symm.trans ax)
    have nd : x≠d := fun e => zero_ne_one ((show dot x D.l=0 by rw [e,dl]).symm.trans ax)
    simp [smallBit,bitValue,spike,atom,ax,c,nz,nd,CharTwo.add_self_eq_zero]
  have nz : a≠b := ab
  constructor
  · intro x; rw [rep]; by_cases xa : x=a <;> by_cases xb : x=b
    · exact (ab (xa.symm.trans xb)).elim
    all_goals simp [atom,xa,xb,ab,Ne.symm ab]
  · intro x hx; rw [rep] at hx
    by_cases xa : x=a
    · rw [xa]; exact bit0 a sa.1
    · by_cases xb : x=b
      · rw [xb]; exact bit0 b sa.2
      · simp [atom,xa,xb] at hx
end Binary57.DoublePeak
