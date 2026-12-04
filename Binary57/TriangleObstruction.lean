import Binary57.TriangleCoordinates
import Binary57.TriangleSlices
import Binary57.TriangleQuadratic
namespace Binary57.Triangle.ChartData
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic TriangleQ
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57} {A:Triangle C} (D:ChartData A)
def embed (a:Word 2) : Word 3 := ![a 0,a 1,0]
def lowL : Word 4 →ₗ[F] Word 3 where
  toFun x := embed (low x)
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> first | rfl | simp [embed,low]
def highL : Word 4 →ₗ[F] Word 2 where
  toFun := high
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
def sliceL : Word 4 →ₗ[F] C := A.U.comp lowL+D.Y.comp highL
def v (i:Fin 3) := D.T (basis3 i)
def f (x:C) := heightParity x.val
def F11 (x:Word 4) := f (D.sliceL x+D.v 0+D.v 1)
def g0 (x:Word 4) : F := if high x=0 then 1 else 0

theorem sliceL_bits (x:Word 4) : A.bits (D.sliceL x)=0 := by
  change A.bits (A.U _+D.Y _)=_
  rw [add_comm,A.bitshift,D.neutral]

theorem pair_sliceL (x:Word 4) (i:Fin 3) : dot (D.v i).val (D.sliceL x).val=lowL x i := by
  change dot (D.T (basis3 i)).val (A.U (lowL x)+D.Y (high x)).val=_
  rw [Submodule.coe_add,dot_add_right,dot_comm _ (D.Y _).val,D.perp,add_zero]
  rw [dot_comm]; change polarMap C (D.T (basis3 i)) (A.U (lowL x))=_
  rw [eval_total _ _ (fun x y => dot_comm _ _),A.form_eval,D.dual]
  simp [dot,basis3,unit,Pi.single_apply,ite_mul]

theorem slice_zero (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (x:Word 4) : f (D.sliceL x)=g0 x := by
  change heightParity (A.U (lowL x)+D.Y (high x)).val=_
  rw [add_comm,A.period_zero _ (D.neutral _)]
  by_cases z:high x=0
  · rw [g0,if_pos z,z,map_zero]; norm_num [heightParity,height,halfBit]; decide
  · rw [g0,if_neg z]; exact A.zero_slice hd ev hi _ (D.neutral _) (D.outside _ z)

theorem slice_one (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) (i:Fin 3) (x:Word 4) : f (D.sliceL x+D.v i)=0 := by
  apply A.one_slice hd ev hi
  have eq : A.bits (D.sliceL x+D.v i)=basis3 i := by
    funext j; change (D.sliceL x).val (A.pt j)+(D.v i).val (A.pt j)=_
    rw [show (D.sliceL x).val (A.pt j)=0 from congrFun (D.sliceL_bits x) j,zero_add]
    exact congrFun (D.dual _) j
  rw [eq]; exact (by decide : ∀ i:Fin 3,wt (basis3 i)=1) _

theorem polynomial (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hi : Function.Injective (column C)) :
    ∀ a b x:Word 4,diff b (diff a D.F11) x=dot a (swap4 b) := by
  let H := diff (D.v 1) (diff (D.v 0) (f (C:=C)))
  have eq (x:Word 4) : D.F11 x=H (D.sliceL x)+g0 x := by
    simp only [H,diff,D.slice_one hd ev hi,D.slice_zero hd ev hi]
    change f (D.sliceL x+D.v 0+D.v 1)=f (D.sliceL x+D.v 1+D.v 0)-0-(0-g0 x)+g0 x
    rw [add_right_comm]; exact (by decide : ∀ a b:F,a=a-0-(0-b)+b) _ _
  intro a b x
  have s := fourth_polarization ev (D.v 0) (D.v 1) (D.sliceL a) (D.sliceL b) (D.sliceL x)
  have orth : dot (D.v 0).val (D.v 1).val=0 := D.orth01
  rw [orth,zero_mul,zero_add,D.pair_sliceL,D.pair_sliceL,D.pair_sliceL,D.pair_sliceL] at s
  change diff (D.sliceL b) (diff (D.sliceL a) H) (D.sliceL x)=_ at s
  have z : diff b (diff a g0) x=a 2*b 3+a 3*b 2 :=
    (by decide +kernel : ∀ a b x:Word 4,diff b (diff a g0) x=a 2*b 3+a 3*b 2) _ _ _
  have d : dot a (swap4 b)=lowL a 0*lowL b 1+lowL b 0*lowL a 1+(a 2*b 3+a 3*b 2) :=
    (by decide : ∀ a b:Word 4,dot a (swap4 b)=lowL a 0*lowL b 1+lowL b 0*lowL a 1+(a 2*b 3+a 3*b 2)) _ _
  simp only [diff,eq,map_add] at s z ⊢
  rw [d]; linear_combination s+z

end Binary57.Triangle.ChartData
