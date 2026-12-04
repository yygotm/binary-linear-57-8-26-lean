import Binary57.TwoLayers
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

def etaChar : Word 2 →+ F := (LinearMap.proj (R:=F) (φ:=fun _ : Fin 2 => F) 0).toAddMonoidHom
def nuChar : Word 2 →+ F := (LinearMap.proj (R:=F) (φ:=fun _ : Fin 2 => F) 1).toAddMonoidHom
def muChar : Word 2 →+ F := etaChar+nuChar

theorem transformed {l : Word 2 →+ F} (hn : l≠0) (ev : ∀ x : C,2 ∣ wt x.val)
    (z : Word 6) :
    D.signedGroup l z = (∑ u,((D.Q z u).val:ℤ)*sign (l u)) -
      2*(∑ u,D.T z u*sign (l u)) := by
  have h := D.weight_char l z
  rw [if_neg hn] at h
  have hz := char_sum l
  rw [if_neg hn] at hz
  have row (u : Word 2) : (D.W z u:ℤ)*sign (l u) =
      28*sign (l u)-2*(((D.Q z u).val:ℤ)*sign (l u))+4*(D.T z u*sign (l u)) := by
    have e := four_height (ev (D.word z u))
    change 4*D.T z u=(D.W z u:ℤ)-28+2*(D.Q z u).val at e
    linear_combination -sign (l u)*e
  change 2*(∑ u,(D.W z u:ℤ)*sign (l u))=0-2^2*D.signedGroup l z at h
  simp_rw [row] at h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hz] at h
  linarith only [h]

theorem three_signs (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) :
    let a := D.T z 0
    let b := D.T z r01
    let c := D.T z r10
    let d := D.T z r11
    D.signedGroup nuChar z= -2*(a-b+c-d) ∧
    D.signedGroup muChar z= -2*(a-b-c+d) ∧
    D.signedGroup etaChar z= -2*(a+b-c-d+sign (D.Q z 0)) := by
  have ne₁ : nuChar≠0 := fun e => (by decide : nuChar r01≠0) (DFunLike.congr_fun e r01)
  have ne₂ : muChar≠0 := fun e => (by decide : muChar r01≠0) (DFunLike.congr_fun e r01)
  have ne₃ : etaChar≠0 := fun e => (by decide : etaChar r10≠0) (DFunLike.congr_fun e r10)
  have ν := D.transformed ne₁ ev z
  have μ := D.transformed ne₂ ev z
  have η := D.transformed ne₃ ev z
  rw [sum_four,sum_four] at ν μ η
  dsimp only
  have hq₁ := D.q_slice ev z r01
  have hq₂ := D.q_slice ev z r10
  have hq₃ := D.q_slice ev z r11
  change D.Q z r01=D.Q z 0+0 at hq₁
  change D.Q z r10=D.Q z 0+1 at hq₂
  change D.Q z r11=D.Q z 0+1 at hq₃
  simp only [add_zero] at hq₁
  rw [hq₁,hq₂,hq₃] at ν μ η
  have signs : sign (nuChar 0)=1 ∧ sign (nuChar r01)= -1 ∧ sign (nuChar r10)=1 ∧ sign (nuChar r11)= -1 ∧
    sign (muChar 0)=1 ∧ sign (muChar r01)= -1 ∧ sign (muChar r10)= -1 ∧ sign (muChar r11)=1 ∧
    sign (etaChar 0)=1 ∧ sign (etaChar r01)=1 ∧ sign (etaChar r10)= -1 ∧ sign (etaChar r11)= -1 := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := signs
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,mul_one,mul_neg,one_mul] at ν μ η
  have bit := (by decide : ∀ t : F,(t.val:ℤ)-(t+1).val = -sign t) (D.Q z 0)
  constructor
  · linarith only [ν]
  constructor
  · linarith only [μ]
  · linarith only [η,bit]

theorem energy_two (ev : ∀ x : C,2 ∣ wt x.val) (z : Word 6) :
    (D.signedGroup nuChar z)^2 + (D.signedGroup muChar z)^2 =
      8*((D.T z 0-D.T z r01)^2+(D.T z r10-D.T z r11)^2) := by
  obtain ⟨h,g,_⟩ := D.three_signs ev z
  rw [h,g]; ring

theorem square_off_zero (hi : Function.Injective (column C)) (l : Word 2 →+ F) :
    (∑ z ∈ (Finset.univ : Finset (Word 6)).erase 0,(D.signedGroup l z)^2) =
      64*(D.group l).card-((D.group l).card:ℤ)^2 := by
  have e := Finset.sum_erase_add (s:=Finset.univ) (fun z => (D.signedGroup l z)^2) (Finset.mem_univ (0:Word 6))
  have base : D.signedGroup l 0=(D.group l).card := by simp [Chart.signedGroup,sign]
  rw [base,D.signed_power hi l] at e
  norm_num1 at e; omega

end Binary57.BalancedChart
