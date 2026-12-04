import Binary57.NineOneFibreForm
import Binary57.MarkSum
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem outside_half_parity (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) :
    ∃ a:F,D.markSum=a • M.G.z ∧
      ∀ b:F,∀ y:Word 4,(D.layerMass (M.e (bits2 b 1,y)):F)=a := by
  have bit:=D.good_sum_line hk ev (by omega) hr (Or.inr m) M.G
  obtain ⟨a,e⟩:∃ a:F,D.markSum=a • M.G.z:=by
    rcases bit with h|h
    · exact ⟨0,h.trans (zero_smul _ _).symm⟩
    · exact ⟨1,h.trans (one_smul _ _).symm⟩
  refine ⟨a,e,fun b y=>?_⟩
  let z:=M.e (bits2 b 1,y)
  have h:=D.heights_plane hk ev (by omega) z
  change 2*D.layerMass z=_ at h
  rw [m] at h
  have eq:D.layerMass z=(D.aConst z:ℤ)-4+2*((D.qBase z).val:ℤ):=by omega
  change (D.layerMass z:F)=a
  rw [eq,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_mul,show ((4:ℤ):F)=0 by decide,
    show ((2:ℤ):F)=0 by decide,sub_zero,zero_mul,add_zero,D.eval_parity hr,e,map_smul,←M.image,
    LinearMap.smul_apply,smul_eq_mul,D.anis_split_pair ev M.e M.form]
  have q : ∀ b:F,∀ y:Word 4,qPair xy (bits2 b 1)+wPair 0 y=1:=by decide
  rw [q,mul_one]

theorem outside_parity_identifies (a b c k l p q s:F) (Y:Word 4)
    (lh:∀ t:F,((D.layerMass (M.e (bits2 t 1,Y)):ℤ):F)=a)
    (form:∀ u:Word 3,
      heightParity (D.word (M.e (bits2 (u 0) 1,Y)) ![u 1,u 2]).val=
        ThreeFibre.value c b k l p q s u) :
    s=a := by
  have cont (u:Word 2):(![u 0,u 1]:Word 2)=u:=by funext i; fin_cases i <;> rfl
  have e: (∑ r:Word 2,ThreeFibre.value c b k l p q s ![0,r 0,r 1])=
      (D.layerMass (M.e (bits2 0 1,Y)):F) := by
    unfold layerMass
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    have h:=form (![0,r 0,r 1])
    change ((D.ht (M.e (bits2 0 1,Y)) ![r 0,r 1]:ℤ):F)=_ at h
    rw [cont] at h
    exact h.symm
  rw [ThreeFibre.half_parity,lh] at e
  exact e

end Binary57.Chart.OneProjection
