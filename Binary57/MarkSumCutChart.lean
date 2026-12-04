import Binary57.HalfQuadraticCut
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (D:Chart C 6 2)

structure MarkCut (s:Word 6) where
  map : (Word 5×F)≃ₗ[F] Word 6
  side:∀ x:Word 5,∀ b:F,D.quotientPair s (map (x,b))=b
  pointSingular:D.qBase (map (0,1))=0

theorem mark_cut (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (s:Word 6) (ns:s≠0) (qs:D.qBase s=0):
    Nonempty (D.MarkCut s) := by
  have c:=D.elliptic_cut_sixteen hk ev br hr s ns qs
  obtain ⟨t,mt⟩:=Finset.card_pos.mp (show 0<(D.outside s).card by omega)
  obtain ⟨E,es,et,q⟩:=D.fifteen_cut_coordinates hk ev br hr s t ns qs mt
  let S:=LocalPrices.slice 5
  refine ⟨⟨S.trans E,fun x b=>?_,?_⟩⟩
  · change D.quotientPair s (E (S (x,b)))=b
    rw [←es,D.cutPair_transport ev E q]
    exact (by decide +kernel : ∀ x:Word 5,∀ b:F,cutPair (cutU 7) (LocalPrices.slice 5 (x,b))=b) x b
  · change D.qBase (E (S (0,1)))=0
    rw [q]
    decide +kernel

namespace MarkCut
variable {D} {s:Word 6} (R:D.MarkCut s)

def point : Word 6:=R.map (0,1)
def base : Word 5→ₗ[F] Word 6:=R.map.toLinearMap.comp (LinearMap.inl F (Word 5) F)
def lin : Word 5→ₗ[F] F:=(D.quotientPair R.point).comp R.base

theorem split (x:Word 5) (b:F):R.map (x,b)=R.base x + b • R.point := by
  change R.map (x,b)=R.map (x,0)+b • R.map (0,1)
  rw [←map_smul,←map_add]
  congr 1
  simp

theorem l_eval (ev:∀ x:C,2∣wt x.val) (x:Word 5) (b:F):
    D.quotientPair (R.map (x,b)) R.point=R.lin x := by
  have alt:D.quotientPair R.point R.point=0:=Symplectic.alternating ev (D.word R.point 0)
  have B:D.quotientPair (R.map (x,b)) R.point=D.quotientPair R.point (R.map (x,b)):=dot_comm _ _
  rw [B,R.split,
    map_add,map_smul,alt,smul_zero,add_zero]
  rfl

theorem sum_side (f:Word 6→ℤ) (b:F):
    (∑ x:Word 5,f (R.map (x,b)))=∑ y:Word 6,D.cutOn f s b y := by
  have t:=Equiv.sum_comp R.map.toEquiv (D.cutOn f s b)
  change (∑ p:Word 5×F,D.cutOn f s b (R.map p))=∑ y:Word 6,D.cutOn f s b y at t
  rw [Fintype.sum_prod_type] at t
  change (∑ x:Word 5,∑ p:F,D.cutOn f s b (R.map (x,p)))=_ at t
  have row (x:Word 5):
      ∑ p:F,D.cutOn f s b (R.map (x,p))=f (R.map (x,b)) :=by
    simp only [cutOn,R.side,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [row] at t
  exact t

theorem sum_eval (ev:∀ x:C,2∣wt x.val) (f:Word 6→ℤ) (b:F):
    D.multEval (D.cutOn f s b) R.point =
      ∑ x:Word 5,f (R.map (x,b))*((R.lin x).val:ℤ) := by
  let H (y:Word 6):ℤ:=f y*((D.quotientPair y R.point).val:ℤ)
  have row (y:Word 6):D.cutOn f s b y*((D.quotientPair y R.point).val:ℤ)=D.cutOn H s b y:=by
    unfold cutOn
    split <;> simp only [H,zero_mul]
  unfold multEval
  simp only [row,←R.sum_side H b,H,R.l_eval ev]

theorem side_degree (f:Word 6→F) (hd:degreeLE 2 f) (b:F):
    degreeLE 2 (fun x:Word 5=>f (R.map (x,b))) := by
  have A:degreeLE 2 (fun y:Word 6=>f (y+b • R.point)):=Binary60.Low.translateDeg 2 (b • R.point) hd
  have B:=degree_precomp (G:=Word 5) (H:=Word 6) 2 R.base.toAddMonoidHom _ A
  have e:(fun x:Word 5=>f (R.map (x,b)))=(fun x:Word 5=>f (R.base x+b • R.point)):=funext (fun x=>congrArg f (R.split x b))
  rw [e]
  exact B

end MarkCut
end Binary57.Chart
