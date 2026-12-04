import Binary57.SquaredScalarWalsh
import Binary57.FullScalarWalsh
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem square_correlation (hi:Function.Injective (column C)) (l:Word 2→+F) (p:Word 6→+F) :
    let n:ℤ:=(D.group l).card
    let a:ℤ:=∑ x:Word 6,sign (p x)*(D.signedGroup l x)^2
    if p=0 then a=64*n else 0≤a ∧ a≤64*n := by
  dsimp only
  let S:=D.group l
  let row (i:Fin 57):Finset (Fin 57):=S.filter (fun j=>D.phase i+D.phase j=p)
  have exp (x:Word 6):sign (p x)*(D.signedGroup l x)^2=
      ∑ i∈S,∑ j∈S,sign ((D.phase i+D.phase j) x)*sign (p x) := by
    simp only [signedGroup,S,pow_two,Finset.sum_mul,Finset.mul_sum,AddMonoidHom.add_apply,sign_add]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  have count:(∑ x:Word 6,sign (p x)*(D.signedGroup l x)^2)=
      64*(∑ i∈S,((row i).card:ℤ)) := by
    simp_rw [exp]
    rw [Finset.sum_comm]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    simp only [char_pair,show (Fintype.card (Word 6):ℤ)=64 by decide]
    have f (i:Fin 57):(∑ j∈S,if D.phase i+D.phase j=p then (64:ℤ) else 0)=64*((row i).card:ℤ):=by
      rw [←Finset.sum_filter]
      simp [row,mul_comm]
    simp only [f,←Finset.mul_sum]
  rw [count]
  by_cases hp:p=0
  · rw [if_pos hp]
    have single (i:Fin 57) (hi':i∈S):row i={i}:=by
      ext j
      simp only [row,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,t⟩
        apply D.phase_inj hi l hj hi'
        rw [hp] at t
        have z:D.phase i+D.phase i=0:=by
          apply AddMonoidHom.ext; intro x
          exact CharTwo.add_self_eq_zero (D.phase i x)
        exact add_left_cancel (t.trans z.symm)
      · rintro rfl
        refine ⟨hi',?_⟩
        rw [hp]
        apply AddMonoidHom.ext; intro x
        exact CharTwo.add_self_eq_zero (D.phase j x)
    rw [Finset.sum_congr rfl (fun i h=>congrArg (fun t:Finset (Fin 57)=>(t.card:ℤ)) (single i h))]
    simp [S]
  · rw [if_neg hp]
    have few (i:Fin 57):(row i).card≤1:=by
      apply Finset.card_le_one.mpr
      intro j hj k hK
      change j∈S.filter _ at hj
      change k∈S.filter _ at hK
      obtain ⟨a,b⟩:=Finset.mem_filter.mp hj
      obtain ⟨c,e⟩:=Finset.mem_filter.mp hK
      exact D.phase_inj hi l a c (add_left_cancel (b.trans e.symm))
    have low:0≤∑ i∈S,((row i).card:ℤ):=Finset.sum_nonneg (fun i _=>Int.natCast_nonneg _)
    have up : (∑ i∈S,((row i).card:ℤ))≤(∑ _i∈S,(1:ℤ)) :=
      Finset.sum_le_sum (fun i _ => by exact_mod_cast few i)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at up
    change (∑ i∈S,((row i).card:ℤ))≤((D.group l).card:ℤ) at up
    exact ⟨by omega,by omega⟩

theorem signedGroup_even (l:Word 2→+F) (n:2∣(D.group l).card) (x:Word 6) :
    (2:ℤ)∣D.signedGroup l x := by
  have h:((D.signedGroup l x):F)=(((D.group l).card:ℕ):F):=by
    unfold signedGroup
    simp only [Int.cast_sum]
    have ss:∀ b:F,(sign b:F)=1:=by decide
    simp [ss]
  rw [(ZMod.natCast_eq_zero_iff _ 2).mpr n] at h
  have k:((D.signedGroup l x):F)=(0:ℤ):=h
  have m:=(ZMod.intCast_eq_intCast_iff' _ _ 2).mp k
  omega

end Binary57.Chart
