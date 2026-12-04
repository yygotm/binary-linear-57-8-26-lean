import Binary57.ModelComparison
import Binary57.ModelTables
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pack8 (x : M) := ∑ i : Fin 8,(x i).val*2^i.val
theorem pack_bound : ∀ x : M,pack8 x<256 := by decide +kernel
def cube8 : Fin 256 ≃ M where
  toFun i := Cost.unpack i.val
  invFun x := ⟨pack8 x,pack_bound x⟩
  left_inv := fun i => Fin.ext ((by decide +kernel : ∀ i : Fin 256,pack8 (Cost.unpack i.val)=i.val) _)
  right_inv := (by decide +kernel : ∀ x : M,Cost.unpack (pack8 x)=x)

def bitAt (x : Fin 256) (i : Fin 8) : Bool := x.val.testBit i.val

theorem list_hits {n : ℕ} (p : Nat → Bool) :
    (∑ x : Fin n,(if p x.val then 1 else 0 : ℕ))=((List.range n).filter p).length := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => if p x then (1:ℕ) else 0) n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.filter_append,List.length_append,ih]; cases e : p n <;> simp [e]

theorem sum_bits {n} (p : Nat → Bool) :
    (∑ x : Fin n,Cost.fieldBit (p x.val))=Cost.fieldBit (((List.range n).filter p).length%2==1) := by
  have b (v : Bool) : Cost.fieldBit v=((if v then 1 else 0 : ℕ):F) := by cases v <;> decide
  simp_rw [b (p _),←Nat.cast_sum,list_hits]
  generalize ((List.range n).filter p).length=k
  unfold Cost.fieldBit
  have e := ZMod.val_natCast 2 k
  rcases Nat.mod_two_eq_zero_or_one k with eq|eq <;> simp [eq] <;> apply ZMod.val_injective <;> first | exact e.trans (by decide) | rw [e,eq]; decide

theorem model_data {n} (k : ℕ) (K : M →ₗ[F] Word n)
    (weights : ∀ x : Fin 256,wt (K (Cost.unpack x.val))=blockWeight k x.val)
    (small : ∀ x : Fin 256,blockWeight k x.val≤8) :
    mass (fModel K)=modelMass k ∧ ∀ s : Bool,∀ i j : Fin 8,
    layerGram (indicatorLayer (fModel K) (qModel K) (Cost.fieldBit s)) i j=Cost.fieldBit (gramBool k s i j) := by
  have values (x : Fin 256) : fModel K (cube8 x)=Cost.fieldBit (blockOdd k x.val) ∧
      qModel K (cube8 x)=Cost.fieldBit (blockQ k x.val) := by
    have eq := weights x; change hammingNorm (K (cube8 x))=blockWeight k x.val at eq
    generalize hw : blockWeight k x.val=w at eq
    have even : 2∣w := by rw [←hw]; exact dvd_mul_right 2 _
    have lo := small x; rw [hw] at lo
    simp only [fModel,qModel,heightParity,height,halfBit,eq,blockOdd,blockQ,hw]
    interval_cases w <;> first | decide | omega
  constructor
  · rw [mass,←cube8.sum_comp]
    have row (x : Fin 256) : (fModel K (cube8 x)).val=(if blockOdd k x.val then 1 else 0) := by
      rw [(values x).1]; cases blockOdd k x.val <;> decide
    simp_rw [row,list_hits]; rfl
  · intro s i j; rw [layerGram,←cube8.sum_comp]
    have row (x : Fin 256) : indicatorLayer (fModel K) (qModel K) (Cost.fieldBit s) (cube8 x)*
          cube8 x i*cube8 x j = Cost.fieldBit (blockOdd k x.val && (blockQ k x.val == s) &&
            x.val.testBit i.val && x.val.testBit j.val) := by
      unfold indicatorLayer; rw [(values x).1,(values x).2]
      change Cost.fieldBit _*(Cost.fieldBit _+(1+Cost.fieldBit s))*Cost.fieldBit _*Cost.fieldBit _=_
      exact (by decide : ∀ a b c d s : Bool,Cost.fieldBit a*(Cost.fieldBit b+(1+Cost.fieldBit s))*
        Cost.fieldBit c*Cost.fieldBit d=Cost.fieldBit (a && (b==s) && c && d)) _ _ _ _ _
    refine (Finset.sum_congr rfl (fun x _ => row x)).trans ?_
    exact sum_bits (n:=256) (fun x => blockOdd k x && (blockQ k x == s) && x.testBit i.val && x.testBit j.val)

theorem support_model {n} (C : BinaryCode n) (k r) (e : M ≃ₗ[F] C) (K : M →ₗ[F] Word (3*k))
    (ev : ∀ x : C,2∣wt x.val) (ke : ∀ x,2∣wt (K x))
    (eq : ∀ x y,dot (e x).val (e y).val=dot (K x) (K y))
    (weights : ∀ x : Fin 256,wt (K (Cost.unpack x.val))=blockWeight k x.val)
    (hk : k∈[2,3,4]) (hr : r+2*k=8) :
    mass (fun x => heightParity (e x).val)%4=(if r=0 then 2 else 0) ∧
    ∀ s : Bool,∀ i j : Fin 8,layerGram (indicatorLayer (fun x => heightParity (e x).val)
      (fun x => halfBit (e x).val) (Cost.fieldBit s)) i j=Cost.fieldBit (targetGram k i j) := by
  let L := C.subtype.comp e.toLinearMap
  obtain ⟨fm,gm⟩ := comparison8 L K (fun x => ev (e x)) ke eq
  have small (x : Fin 256) : blockWeight k x.val≤8 := by
    have b := List.length_filter_le (fun i => x.val.testBit (2*i) || x.val.testBit (2*i+1)) (List.range k)
    simp only [List.length_range] at b; unfold blockWeight
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
  obtain ⟨m,g⟩ := model_data k K weights small
  rewrite [m] at fm
  refine ⟨?_,fun s i j => (gm _ i j).trans ((g s i j).trans (congrArg _ (model_gram_table k hk s i j)))⟩
  change mass (fModel L)%4=_
  rw [fm]; obtain ⟨a,b,c⟩ := model_mass_table
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl <;> split_ifs <;> omega

end Binary57.Symplectic
