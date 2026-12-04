import Binary57.TwoSigns
import Binary57.TwoCounts
namespace Binary57.BalancedChart
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp mem_supp)
open scoped BigOperators Classical
set_option maxRecDepth 4096
variable {C : BinaryCode 57} (D : BalancedChart C)

noncomputable def energy (z : Word 6) : ℤ :=
  (D.signedGroup nuChar z)^2+(D.signedGroup muChar z)^2

theorem eleven_baseline (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2 ∣ wt x.val) (top : ∀ x : C,wt x.val≤48)
    (balanced : delta C=128) (dim : Module.finrank F (radical C)=2) (m : D.m=11) :
    D.W 0 r01=32 ∧ D.W 0 r10=30 ∧ D.W 0 r11=30 ∧
    (D.group nuChar).card=16 ∧ (D.group muChar).card=16 ∧ (D.group etaChar).card=14 := by
  have spec := D.root_spectrum hk hd ev top balanced dim
  have sum := D.sum_weights 0
  rw [sum_four,D.W00,D.a_zero,m] at sum
  have a : D.W 0 r01=32 := by omega
  have b : D.W 0 r10=30 := by omega
  have c : D.W 0 r11=30 := by omega
  refine ⟨a,b,c,?_⟩
  have eq (l : Word 2 →+ F) (nz : l≠0) := D.weight_char l (0:Word 6)
  have coef (l : Word 2 →+ F) (nz : l≠0) :
      2*(32*sign (l r01)+30*sign (l r10)+30*sign (l r11))= -4*((D.group l).card:ℤ) := by
    have h := eq l nz
    rw [if_neg nz,sum_four] at h
    change 2*(_+_+_+_) = (0:ℤ)-2^2*D.signedGroup l 0 at h
    have s : D.signedGroup l 0=(D.group l).card := by simp [Chart.signedGroup,sign]
    change 2*((D.W 0 0:ℤ)*sign (l 0)+(D.W 0 r01:ℤ)*sign (l r01)+
      (D.W 0 r10:ℤ)*sign (l r10)+(D.W 0 r11:ℤ)*sign (l r11))=_ at h
    rw [D.W00,a,b,c,s] at h
    push_cast at h
    linarith only [h]
  have ne₁ : nuChar≠0 := fun e => (by decide : nuChar r01≠0) (DFunLike.congr_fun e r01)
  have ne₂ : muChar≠0 := fun e => (by decide : muChar r01≠0) (DFunLike.congr_fun e r01)
  have ne₃ : etaChar≠0 := fun e => (by decide : etaChar r10≠0) (DFunLike.congr_fun e r10)
  have u := coef nuChar ne₁; have v := coef muChar ne₂; have w := coef etaChar ne₃
  change (2*(32*(-1)+30*1+30*(-1)):ℤ)=_ at u
  change (2*(32*(-1)+30*(-1)+30*1):ℤ)=_ at v
  change (2*(32*1+30*(-1)+30*(-1)):ℤ)=_ at w
  omega

 

theorem scalar_energy (a b c d p h : ℤ)
    (bounds : ∀ v ∈ ([a,b,c,d] : List ℤ),0≤v ∧ v≤5 ∧ v%2=p)
    (total : a+b+c+d=h) (hs : h=0 ∨ h=2 ∨ h=4 ∨ h=6) :
    8*((a-b)^2+(c-d)^2) ≤ (if h=0 then 0 else if h=2 then 32 else if h=4 then 128 else 160)-128*p := by
  obtain ⟨ha,ua,pa⟩ := bounds a (by simp)
  obtain ⟨hb,ub,pb⟩ := bounds b (by simp)
  obtain ⟨hc,uc,pc⟩ := bounds c (by simp)
  obtain ⟨hd,ud,pd⟩ := bounds d (by simp)
  let x := |a-b|
  let y := |c-d|
  have hx : x=0 ∨ x=2 ∨ x=4 := by dsimp [x]; rw [abs_eq_max_neg]; omega
  have hy : y=0 ∨ y=2 ∨ y=4 := by dsimp [y]; rw [abs_eq_max_neg]; omega
  have budget : x+y ≤ h-4*p := by dsimp [x,y]; simp only [abs_eq_max_neg]; omega
  have he : (a-b)^2=x^2 := (sq_abs _).symm
  have hf : (c-d)^2=y^2 := (sq_abs _).symm
  have parity : p=0 ∨ p=1 := by omega
  rw [he,hf]
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;>
    rw [hx,hy] at budget ⊢ <;> norm_num1 <;> split_ifs <;> omega

theorem single_large {a b c d : ℤ} (bounds : ∀ v ∈ ([a,b,c,d]:List ℤ),0≤v ∧ v≤4 ∧ v%2=0)
    (total : a+b+c+d=4) (energy : 8*((a-b)^2+(c-d)^2)=128) :
    a=4 ∨ b=4 ∨ c=4 ∨ d=4 := by
  by_contra! no
  obtain ⟨a₀,_,a₁⟩ := bounds a (by simp); obtain ⟨b₀,_,b₁⟩ := bounds b (by simp)
  obtain ⟨c₀,_,c₁⟩ := bounds c (by simp); obtain ⟨d₀,_,d₁⟩ := bounds d (by simp)
  have ab : (a-b)^2≤4 := by nlinarith [mul_nonneg (show 0≤2-(a-b) by omega) (show 0≤2+(a-b) by omega)]
  have cd : (c-d)^2≤4 := by nlinarith [mul_nonneg (show 0≤2-(c-d) by omega) (show 0≤2+(c-d) by omega)]
  omega

end Binary57.BalancedChart
