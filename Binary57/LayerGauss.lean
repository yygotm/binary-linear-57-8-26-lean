import Binary57.LayerProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (bitCases supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

 

def blockGauss : Nat → F → F → ℤ
  | 0,_,_ => 1
  | n+1,s,a => blockGauss n s a+sign (s+a)*blockGauss n s (a+1)

theorem ten_signs : ∀ b : Fin 11,
    0≤blockGauss b.val 0 0*blockGauss (10-b.val) 0 0 ∧
    blockGauss b.val 1 0*blockGauss (10-b.val) 1 0≤0 := by decide +kernel

variable {Y : Type*} [Fintype Y] [DecidableEq Y]
def shiftBit (t a b : F) := if t=0 then a else b
def contribution (P : Y → M) (q : M → F) (c : Y → F) (a b : F) (U : Finset Y) :=
  sign (q (∑ i∈U,P i)+∑ i∈U,shiftBit (c i) a b)

theorem two_blocks (P : Y → M) (q : M → F) (s : F) (c : Y → F) (q0 : q 0=0)
    (lit : ∀ i,q (P i)=s) (law : ∀ x y,q (x+y)=q x+q y+layerPair x y)
    (pair : ∀ i j,i≠j → layerPair (P i) (P j)=if c i=c j then 1 else 0)
    (T : Finset Y) (a b : F) :
    (∑ U∈T.powerset,contribution P q c a b U)=
      blockGauss (T.filter (fun i => c i=0)).card s a*blockGauss (T.filter (fun i => c i≠0)).card s b := by
  induction T using Finset.induction_on generalizing a b with
  | empty => simp [contribution,q0,blockGauss,sign]
  | @insert i T fresh ih =>
    rw [Finset.sum_powerset_insert fresh,ih]
    have row (U : Finset Y) (mem : U∈T.powerset) :
        contribution P q c a b (insert i U)=sign (s+shiftBit (c i) a b)*
          contribution P q c (if c i=0 then a+1 else a) (if c i=0 then b else b+1) U := by
      have sub := Finset.mem_powerset.mp mem
      have absent : i∉U := fun h => fresh (sub h)
      have cross : layerPair (P i) (∑ j∈U,P j)=∑ j∈U,if c i=c j then 1 else 0 := by
        let l := dotHom (switched (P i))
        have eq := map_sum l P U
        have sym (x : M) : l x=layerPair (P i) x := dot_comm _ _
        rw [←sym,eq]
        apply Finset.sum_congr rfl; intro j hj
        rw [sym,pair i j (fun h => absent (h ▸ hj))]
      simp only [contribution,Finset.sum_insert absent,law,lit,cross,←sign_add]
      congr 1
      have flip (j : Y) :
          shiftBit (c j) (if c i=0 then a+1 else a) (if c i=0 then b else b+1)=
          shiftBit (c j) a b+(if c i=c j then 1 else 0) := by
        rcases bitCases (c i) with h|h <;> rcases bitCases (c j) with e|e <;> simp [shiftBit,h,e]
      simp only [flip,Finset.sum_add_distrib]; ring
    rw [Finset.sum_congr rfl row,←Finset.mul_sum,ih]
    by_cases h : c i=0
    · have absent : i∉T.filter (fun j => c j=0) := fun hit => fresh (Finset.mem_filter.mp hit).1
      simp [Finset.filter_insert,shiftBit,h,absent,blockGauss]; ring
    · have absent : i∉T.filter (fun j => c j≠0) := fun hit => fresh (Finset.mem_filter.mp hit).1
      simp [Finset.filter_insert,shiftBit,h,absent,blockGauss]; ring

def binarySubsets : (Y → F) ≃ Finset Y where
  toFun x := Finset.univ.filter (fun i => x i≠0)
  invFun U := fun i => if i∈U then 1 else 0
  left_inv x := by funext i; rcases bitCases (x i) with h|h <;> simp [h]
  right_inv U := by ext i; by_cases h : i∈U <;> simp [h]

theorem uniform_sum {X : Type*} [Fintype X] [AddCommGroup X] (L : X →+ M) (onto : Function.Surjective L) (f : M → ℤ) :
    256*(∑ x,f (L x))=(Fintype.card X:ℤ)*∑ t,f t := by
  have shift (t : M) : (∑ x,f (L x+t))=∑ x,f (L x) := by
    obtain ⟨y,rfl⟩ := onto t
    simp only [←map_add]; exact Equiv.sum_comp (Equiv.addRight y) (fun x => f (L x))
  have per (x : X) : (∑ t,f (L x+t))=∑ t,f t := Equiv.sum_comp (Equiv.addLeft (L x)) f
  have e := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun t x => f (L x+t))
  simp only [shift,per,Finset.sum_const,Finset.card_univ,show Fintype.card M=256 by decide,nsmul_eq_mul] at e
  exact e

theorem quadratic_sign (f : M → F) (deg : degreeLE 6 f)
    (mat : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j)) (ten : (supp f).card=10)
    (q : M → F) (q0 : q 0=0) (s : F) (lit : ∀ x∈supp f,q x=s)
    (law : ∀ x y,q (x+y)=q x+q y+layerPair x y) :
    (s=0 → 0≤∑ x,sign (q x)) ∧ (s=1 → (∑ x,sign (q x))≤0) := by
  let Y := supp f
  let P (y : Y) := y.val
  obtain ⟨c,pair⟩ := ten_partition f deg mat ten
  let T := (Finset.univ : Finset Y)
  let b := (T.filter (fun i => c i=0)).card
  let e := (T.filter (fun i => c i≠0)).card
  have counts : b+e=10 := (Finset.card_filter_add_card_filter_not (s:=T) (p:=fun i => c i=0)).trans
    (Finset.card_univ.trans ((Fintype.card_coe _).trans ten))
  have block := two_blocks P q s c q0 (fun y => lit _ y.property) law pair T 0 0
  have uniform := uniform_sum (synth P).toAddMonoidHom (fun x => ⟨_,synthesis f mat x⟩) (fun x => sign (q x))
  have bx (U : Finset Y) : synth P (binarySubsets.symm U)=∑ i∈U,P i := by
    change (∑ i,(if i∈U then (1:F) else 0) • P i)=_
    simp only [ite_smul,one_smul,zero_smul,←Finset.sum_filter]
    congr 1; ext i; simp
  have contrib (U : Finset Y) : contribution P q c 0 0 U=sign (q (synth P (binarySubsets.symm U))) := by
    rw [bx]; simp [contribution,shiftBit]
  rw [Finset.powerset_univ,Finset.sum_congr rfl (fun U _ => contrib U),
    Equiv.sum_comp binarySubsets.symm (fun y => sign (q (synth P y)))] at block
  change 256*(∑ x,sign (q (synth P x)))=(Fintype.card (Y → F):ℤ)*_ at uniform
  rw [block] at uniform
  have size : Fintype.card (Y → F)=1024 := by rw [Fintype.card_fun,Fintype.card_coe,ten]; decide
  rw [size] at uniform
  have t := ten_signs ⟨b,by omega⟩
  change 0≤blockGauss b 0 0*blockGauss (10-b) 0 0 ∧ blockGauss b 1 0*blockGauss (10-b) 1 0≤0 at t
  rw [show 10-b=e by omega] at t
  change 256*(blockGauss b s 0*blockGauss e s 0)=_*_ at uniform
  constructor <;> rintro rfl <;> omega
end Binary57.Symplectic
