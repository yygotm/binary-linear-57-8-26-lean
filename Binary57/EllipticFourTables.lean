import Binary57.EllipticProfile
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}
abbrev Kind57:=Option (Fin 10×Bool)
def rd (r:Fin 4):ℤ:=![0,0,1,2] r
def rf32 (r:Fin 4):ℤ:=![9,11,14,17] r
def rf36 (r:Fin 4):ℤ:=![32,31,28,25] r
def atab (r:Fin 4) (i:Fin 10):ℤ:=![109,74-rd r,26,11+3*rd r,1,34-3*rd r,0,rd r,0,0] i
def mtab (r:Fin 4) (i:Fin 10):ℤ:=![0,57-rf32 r-rf36 r-rd r,0,rf32 r,0,rf36 r,0,rd r,0,0] i
def pop (r:Fin 4) : Kind57→ℤ
  | none => 1
  | some (i,true) => mtab r i
  | some (i,false) => atab r i-mtab r i

theorem actual_table (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) :
    ∃ r:Fin 4,(∀ i:Fin 10,A57 C i=atab r i) ∧ ∀ i:Fin 10,flags57 C i=mtab r i := by
  obtain ⟨e,j,sum,mom,cube⟩:=weights_and_flags hk hd ev hf hi ell hr empty top
  obtain ⟨_,a,b,c,s,f,u,v⟩:=distribution13 hk hd ev hf hi ell hr empty top
  obtain ⟨out,heavy,lim⟩:=flag_shape hk hd ev hf hi ell hr empty top
  have dp:0≤A57 C 7:=Int.natCast_nonneg _
  have cap:flags57 C 3≤A57 C 3:=(lim 3).2
  have cases:(A57 C 7=0 ∧ flags57 C 3=9 ∧ flags57 C 5=32) ∨
    (A57 C 7=0 ∧ flags57 C 3=11 ∧ flags57 C 5=31) ∨
    (A57 C 7=1 ∧ flags57 C 3=14 ∧ flags57 C 5=28) ∨
    (A57 C 7=2 ∧ flags57 C 3=17 ∧ flags57 C 5=25):=by
    have opts:A57 C 7=0 ∨ A57 C 7=1 ∨ A57 C 7=2:=by omega
    have s3:A57 C 3=11+3*A57 C 7:=by omega
    have mm:flags57 C 3+2*flags57 C 5=73-3*A57 C 7:=by omega
    have cc:0≤4-2*A57 C 7+2*(flags57 C 3-(11+3*A57 C 7)):=by omega
    have up:flags57 C 3≤11+3*A57 C 7:=by omega
    clear * - opts mm cc up
    rcases opts with hd0|hd1|hd2
    · rw [hd0] at mm cc up; have k:flags57 C 5=31 ∨ flags57 C 5=32:=by omega
      rcases k with k|k
      · exact Or.inr (Or.inl ⟨hd0,by omega,k⟩)
      · exact Or.inl ⟨hd0,by omega,k⟩
    · rw [hd1] at mm cc up; exact Or.inr (Or.inr (Or.inl ⟨hd1,by omega,by omega⟩))
    · rw [hd2] at mm cc up; exact Or.inr (Or.inr (Or.inr ⟨hd2,by omega,by omega⟩))
  have make (r:Fin 4) (d:A57 C 7=rd r) (x:flags57 C 3=rf32 r) (y:flags57 C 5=rf36 r) :
      (∀ i:Fin 10,A57 C i=atab r i) ∧ ∀ i:Fin 10,flags57 C i=mtab r i := by
    have m1:flags57 C 1=57-rf32 r-rf36 r-rd r:=by omega
    have z0:=out 0 (by decide); have z2:=out 2 (by decide); have z4:=out 4 (by decide)
    have z6:=out 6 (by decide); have z8:=out 8 (by decide)
    have f7:=heavy 7 (Or.inl rfl); have f9:=heavy 9 (Or.inr rfl)
    constructor <;> intro i <;> fin_cases i <;> simp [atab,mtab,Fin.isValue] <;> omega
  rcases cases with ⟨p,q,t⟩|⟨p,q,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · exact ⟨0,make 0 p q t⟩
  · exact ⟨1,make 1 p q t⟩
  · exact ⟨2,make 2 p q t⟩
  · exact ⟨3,make 3 p q t⟩

noncomputable def kind57 (x:C):Kind57:=if x=0 then none else some (⟨wtIndex x%10,Nat.mod_lt _ (by decide)⟩,decide (Z57 x=1))

theorem actual_sum (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44)
    (r:Fin 4) (ha:∀ i:Fin 10,A57 C i=atab r i) (hm:∀ i:Fin 10,flags57 C i=mtab r i) (f:Kind57→ℤ) :
    (∑ x:C,f (kind57 x))=∑ t:Kind57,pop r t*f t := by
  let G (i:ℕ) (z:ℤ):=f (some (⟨i%10,Nat.mod_lt _ (by decide)⟩,decide (z=1)))
  have eq:=joint_congr hd ev hi hr top G (fun x:C=>f (kind57 x)) (fun x nz=>by simp [G,kind57,nz])
  rw [eq,Fintype.sum_option]; simp only [kind57,if_pos rfl,pop,one_mul,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [←Fin.sum_univ_eq_sum_range]
  congr 1; apply Finset.sum_congr rfl; intro i _
  simp only [G,Nat.mod_eq_of_lt i.isLt,pop,ha,hm,show decide ((0:ℤ)=1)=false by decide,decide_true]; ring

theorem positive_pop (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=0) (top:∀ x:C,wt x.val≤44)
    (r:Fin 4) (ha:∀ i:Fin 10,A57 C i=atab r i) (hm:∀ i:Fin 10,flags57 C i=mtab r i) (x:C) :
    0<pop r (kind57 x) := by
  let k:=kind57 x
  have e:=actual_sum hd ev hi hr top r ha hm (fun t=>if t=k then (1:ℤ) else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  have pos:1≤∑ y:C,if kind57 y=k then (1:ℤ) else 0:=by
    have v:=Finset.single_le_sum (s:=(Finset.univ:Finset C)) (f:=fun y=>if kind57 y=k then (1:ℤ) else 0)
      (fun y _=>by split <;> decide) (Finset.mem_univ x)
    simpa only [show kind57 x=k from rfl,ite_true] using v
  change 0<pop r k; omega
end Binary57.Marks
