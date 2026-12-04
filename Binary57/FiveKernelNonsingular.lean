import Binary57.FiveSingularLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem kernel_two_nondegenerate (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=5)
    (even:∀ y,2∣D.aConst y) :
    Function.Injective (Symplectic.restrictPair D.quotientPair D.constantMap.ker) := by
  let K:=D.constantMap.ker
  obtain ⟨_,four⟩:=D.five_even_image hk hd ev ub m even
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x z; by_contra ne
  have exists_other:∃ y:K,y≠0 ∧ y≠x := by
    by_contra! all
    let S : Finset K := {0,x}
    have sub:(Finset.univ:Finset K)⊆S:=by
      intro y _
      by_cases z:y=0
      · simp [S,z]
      · simp [S,all y z]
    have b:=Finset.card_le_card sub
    rw [Finset.card_univ,show Fintype.card K=4 from four] at b
    have cap : S.card≤2 := by
      have h:=Finset.card_insert_le (0:K) ({x}:Finset K)
      change S.card≤_ at h; simpa using h
    omega
  obtain ⟨y,ny,yx⟩:=exists_other
  have non (a:K) (na:a≠0):D.qBase a.val=1:=
    D.kernel_anisotropic hk hd ev ub m a.val a.property (fun h=>na (Subtype.ext h))
  have nn:x+y≠0:=fun h=>yx (Subtype.ext (((add_eq_zero_iff_eq _ _).mp (congrArg (fun z:K=>z.val) h)).symm))
  have q:=non _ nn
  change D.qBase (x.val+y.val)=1 at q
  rw [D.base_add ev,non _ ne,non _ ny] at q
  have o:=DFunLike.congr_fun z y
  change D.quotientPair x.val y.val=0 at o
  rw [show D.quotientPair y.val x.val=D.quotientPair x.val y.val from dot_comm _ _,o] at q
  exact (by decide : ¬(1+1+0:F)=1) q
end Binary57.Chart
