import Binary57.CostModels
namespace Binary57.Cost
open BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def layerIndex (n z : Nat) := if n=48 then z else 64+z

theorem weightParity : ∀ (i : Fin 9) (x : Fin 128),((modelWeights i)[x.val]!)%2=x.val/64 := by decide +kernel

structure PairData (i : Fin 9) (q : Nat) where
  u : Fin 128 → Nat
  v : Fin 128 → Nat
  shape : ∀ x : Fin 128,x.val≠0 → u x+v x+(52-heavyN i)/2=(modelWeights i)[x.val]!
  parity : ∀ x : Fin 128,x.val≠0 → u x%2=if layerValue (heavyN i) q x then 0 else 1
  zeros48 : heavyN i=48 → q.testBit 0=false
  zeroCost : u 0*v 0=0
  total : (∑ x,u x*v x) ≤ (if heavyN i=48 then 31 else 50)

theorem n_values (i : Fin 9) : heavyN i=48 ∨ heavyN i=46 := by unfold heavyN; split <;> simp

theorem data_forced {i q} (h : PairData i q) : ∀ z<64,mandated (heavyN i) z (modelWeights i)=true →
    q.testBit z=wantedBit (heavyN i) z := by
  intro z l m
  rcases n_values i with n|n
  · rw [n] at m ⊢; by_cases e : z=0
    · simpa [e,wantedBit] using h.zeros48 n
    simp [mandated,e] at m
    have fig := h.shape ⟨z,by omega⟩ e; have par := h.parity ⟨z,by omega⟩ e
    simp only [n,m] at fig
    simp [n,layerValue,Nat.mod_eq_of_lt l] at par
    cases bit : q.testBit z <;> simp_all [wantedBit]
  · rw [n] at m ⊢; simp [mandated] at m
    let x : Fin 128 := ⟨64+z,by omega⟩
    have ne : x.val≠0 := by dsimp [x]; omega
    have fig := h.shape x ne; have par := h.parity x ne
    have low : x.val%64=z := by dsimp [x]; omega
    have ge : ¬x.val<64 := by dsimp [x]; omega
    change _+_+(52-heavyN i)/2=(modelWeights i)[64+z]! at fig
    rw [n,m] at fig; simp [n,layerValue,low,ge] at par
    cases bit : q.testBit z <;> simp_all [wantedBit]

theorem range_sum {k : ℕ} (f : Nat → Nat) : ((List.range k).map f).sum=∑ x : Fin k,f x.val := by
  rw [←List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp

theorem preliminary_le {i q} (h : PairData i q) :
    preliminary (heavyN i) q (modelWeights i)≤∑ x,h.u x*h.v x := by
  let n := heavyN i
  let index (z : Fin 64) : Fin 128 := ⟨layerIndex n z,by unfold layerIndex; split <;> omega⟩
  let pay := fun z : Nat => if q.testBit z || (n==48 && z==0) then 0
    else if n=48 then (modelWeights i)[z]!-3 else (modelWeights i)[64+z]!-4
  have per (z : Fin 64) : pay z.val≤h.u (index z)*h.v (index z) := by
    by_cases b : q.testBit z.val=true
    · simp [pay,b]
    have bit : q.testBit z.val=false := Bool.eq_false_of_not_eq_true b
    by_cases ez : n=48 ∧ z.val=0
    · simp [pay,ez.1,ez.2]
    have nz : (index z).val≠0 := by dsimp [index,layerIndex]; split_ifs <;> omega
    have shape := h.shape (index z) nz; have par := h.parity (index z) nz
    have ns : n=48 ∨ n=46 := n_values i
    have p1 : h.u (index z)%2=1 := by
      change _=if layerValue n q (index z).val then 0 else 1 at par
      rcases ns with w|w
      · simpa [index,layerIndex,w,layerValue,bit,Nat.mod_eq_of_lt z.isLt] using par
      · simpa [index,layerIndex,w,layerValue,bit,show (64+z.val)%64=z.val by omega,
          show ¬64+z.val<64 by omega] using par
    have sumEven : 2∣(h.u (index z)+h.v (index z)) := by
      have e := weightParity i (index z)
      change _+_+(52-n)/2=(modelWeights i)[(index z).val]! at shape
      rcases ns with w|w
      · have ind : (index z).val=z.val := by simp [index,layerIndex,w]
        rw [ind,w] at shape; rw [ind] at e; have := z.isLt; omega
      · have ind : (index z).val=64+z.val := by simp [index,layerIndex,w]
        rw [ind,w] at shape; rw [ind] at e; have := z.isLt; omega
    have cost : h.u (index z)+h.v (index z)-1≤h.u (index z)*h.v (index z) := by
      obtain ⟨a,ha⟩ : ∃ a,h.u (index z)=a+1 := ⟨h.u (index z)-1,by omega⟩
      obtain ⟨b,hb⟩ : ∃ b,h.v (index z)=b+1 := ⟨h.v (index z)-1,by omega⟩
      rw [ha,hb]
      have e : a+1+(b+1)-1=a+b+1 := by omega
      rw [e]; nlinarith [Nat.zero_le (a*b)]
    apply le_trans ?_ cost
    change _+_+(52-n)/2=_ at shape
    rcases ns with w|w
    · have ne : z.val≠0 := by omega
      simp [pay,bit,w,ne]; change _+_+(52-n)/2=(modelWeights i)[(index z).val]! at shape
      have ind : (index z).val=z.val := by simp [index,layerIndex,w]
      rw [ind,w] at shape; omega
    · simp [pay,bit,w]
      have ind : (index z).val=64+z.val := by simp [index,layerIndex,w]
      rw [ind,w] at shape; omega
  have inj : Function.Injective index := by
    intro a b eq; have e := congrArg Fin.val eq
    apply Fin.ext; dsimp only [index,layerIndex] at e; split_ifs at e <;> omega
  have cut := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image index))
    (f:=fun x => h.u x*h.v x) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)] at cut
  change ((List.range 64).map pay).sum≤_; rw [range_sum]
  exact (Finset.sum_le_sum (fun z _ => per z)).trans cut

theorem data_impossible {i q} (h : PairData i q) (quad : QuadraticMask q)
    (counts : countZeros q∈[16,24,28,36,40]) (g : Word 7 → F) (degree : degreeLE 3 g)
    (j : Fin 128 → Bool) (at0 : j 0=true)
    (bits : ∀ x : Fin 128,x.val≠0 → j x=decide (h.u x/2%2=1))
    (sectionBit : ∀ x : Fin 128,g (unpack x.val)=fieldBit (j x ^^ (((quartics q).filter (monomialAt x.val)).length%2==1))) :
    False := by
  have vi : viable (heavyN i) q (modelWeights i)=true := by
    simp [viable,counts, (preliminary_le h).trans h.total]
  have overBudget := nine_model_obstruction i quad (data_forced h) vi g degree j sectionBit
  have bound (x : Fin 128) : (if j x then (costs (heavyN i) q x (modelWeights i)[x.val]!).2 else
      (costs (heavyN i) q x (modelWeights i)[x.val]!).1)≤h.u x*h.v x := by
    by_cases zero : x.val=0
    · obtain rfl : x=0 := Fin.ext zero; simp [costs,at0]
    have s := h.shape x zero
    have sum : (modelWeights i)[x.val]!-(52-heavyN i)/2=h.u x+h.v x := by omega
    have pt := price_lower (q:=q) (n:=heavyN i) (b:=(modelWeights i)[x.val]!) (u:=h.u x) zero (by omega) (h.parity x zero)
    rw [sum,Nat.add_sub_cancel_left] at pt
    rw [bits x zero]; split_ifs at pt ⊢ <;> simp_all <;> omega
  have U := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => bound x)
  exact (not_lt_of_ge (U.trans h.total)) overBudget
end Binary57.Cost
