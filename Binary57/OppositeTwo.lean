import Binary57.SectorCoordinates
namespace Binary57.Marks.StarFrame.Axes
open Binary58 BinaryBasics CodeArithmetic Symplectic EdgeColor
open scoped Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} {A:StarFrame C} (J:Axes A)
theorem opposite_two (ev:∀ x:C,2∣wt x.val) (b:Bool) (S:Finset C) (h:C)
    (all:∀ x∈S,A.projection x=0 ∧ axis (!b) (J.t x) ∧ dot h.val x.val=1):S.card≤2:=by
  let f (x:C):Word 2:=half (!b) (J.t x)
  let w:=f h
  let T:=(Finset.univ:Finset (Word 2)).filter (fun z=>w 0*z 1+w 1*z 0=1)
  have cap:T.card≤2:=(by decide : ∀ u:Word 2,((Finset.univ:Finset (Word 2)).filter (fun z=>u 0*z 1+u 1*z 0=1)).card≤2) w
  have inj:Set.InjOn f (S:Set C):=by
    intro x mx y my eq; have a:=all x mx; have d:=all y my
    apply J.sector_inj (!b) a.2.1 d.2.1; exact Prod.ext (a.1.trans d.1.symm) eq
  have sub:S.image f⊆T:=by
    intro z mz; obtain ⟨x,mx,rfl⟩:=Finset.mem_image.mp mz; obtain ⟨zero,axisx,one⟩:=all x mx
    have p:=(J.sector_pair ev (!b) h x axisx).symm.trans one
    change modelPair (A.projection h) (A.projection x)+(w 0*f x 1+w 1*f x 0)=1 at p
    rw [zero,(by decide : ∀ u:Word 4,modelPair u 0=0) _,zero_add] at p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩
  have c:=Finset.card_le_card sub; rw [Finset.card_image_of_injOn inj] at c; exact c.trans cap
end Binary57.Marks.StarFrame.Axes
