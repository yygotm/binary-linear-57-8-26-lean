import Binary57.Supports

namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp card_supp mulDeg addDeg sumDeg monoDegree monoDegBound constDeg coordDeg)
open scoped BigOperators Classical
set_option maxRecDepth 4096

theorem mass_xor {X} [Fintype X] (f g : X → F) :
    mass (fun x => f x+g x)+2*mass (fun x => f x*g x)=mass f+mass g := by
  unfold mass; rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => (by decide : ∀ a b : F,(a+b).val+2*(a*b).val=a.val+b.val) _ _)

theorem cubic_mass_four {f : M → F} (d : degreeLE 3 f) : 4∣mass f := by
  obtain ⟨A,small,eq⟩ := anf_of_degree d
  have sum (S : Finset (Finset (Fin 8))) (le : ∀ b∈S,b.card≤3) :
      4∣mass (fun x => ∑ b∈S,mono b x) := by
    induction S using Finset.induction_on with
    | empty => simp [mass]
    | insert b S nb ih =>
      have db := le b (Finset.mem_insert_self _ _)
      have sub (k) (hk : k∈S) := le k (Finset.mem_insert_of_mem hk)
      have div := ih sub
      let a := fun x : M => ∑ k∈S,mono k x
      have da : degreeLE 3 a := sumDeg _ _ _ (fun k hk => monoDegBound (monoDegree k) (sub k hk))
      have h := support_even (mulDeg 3 3 (monoDegBound (monoDegree b) db) da) (by decide)
      rw [card_supp] at h
      have bm : 4∣mass (mono b) := by
        rw [mono_mass]; exact pow_dvd_pow 2 (show 2≤8-b.card by omega)
      have w := mass_xor (mono b) a
      simp only [Finset.sum_insert nb]; change 4∣mass (fun x => mono b x+a x)
      change 4∣mass a at div; omega
  have h := sum A small
  simpa only [← funext eq] using h

 
theorem quartic_mass_mod {f g : M → F} (fd : degreeLE 4 f) (gd : degreeLE 3 g) :
    mass (fun x => f x+g x)%4=mass f%4 := by
  have v := mass_xor f g
  have h := support_even (mulDeg 4 3 fd gd) (by decide)
  rw [card_supp] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := cubic_mass_four gd
  rw [ha,hb] at v
  have e := congrArg (fun j : ℕ => j%4) v
  simpa [Nat.add_mod,← Nat.mul_assoc] using e

def indicatorLayer (f q : M → F) (s : F) (x : M) := f x*(q x+(1+s))

theorem layer_difference {f₀ q₀ c l : M → F} (fd : degreeLE 4 f₀) (qd : degreeLE 2 q₀)
    (cd : degreeLE 3 c) (ld : degreeLE 1 l) (s : F) :
    degreeLE 5 (fun x => indicatorLayer (fun y => f₀ y+c y) (fun y => q₀ y+l y) s x-
      indicatorLayer f₀ q₀ s x) := by
  have q := addDeg 2 (addDeg 2 qd (monoDegBound ld (by decide))) (constDeg 2 (1+s))
  have g := addDeg 5 (mulDeg 4 1 fd ld) (mulDeg 3 2 cd q)
  convert g using 1
  funext x; dsimp [indicatorLayer]; ring

def layerGram (f : M → F) (i j : Fin 8) : F := ∑ x,f x*x i*x j

theorem gram_unchanged {f g : M → F} (d : degreeLE 5 (fun x => f x-g x)) (i j : Fin 8) :
    layerGram f i j=layerGram g i j := by
  have v := degree_sum_zero (mulDeg 6 1 (mulDeg 5 1 d (coordDeg i)) (coordDeg j)) (by decide)
  simpa only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero,layerGram] using v

end Binary57
