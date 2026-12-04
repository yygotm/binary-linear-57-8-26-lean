import Binary57.ScalarSolve
import Binary57.PairNormalBase
namespace Binary57.LocalPrices.ThirteenTranslated
open BinaryBasics CodeArithmetic ScalarLinear PairNormal
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def pointsA : Finset (Word 6) := ((#[5,6,10,11,13,15,17,19,20,21,25,26,28,29,30,31,33,34,36,37,38,39,40,42,46,47,50,51,53,55,56,57,58,59,60,63].toList.map pt).toFinset)
def pointsE : Finset (Word 6) := ((#[0,1,2,3,4,8,12,16,32,48].toList.map pt).toFinset)
def v (x:Word 6):ℤ := if x∈pointsA then 2 else if x∈pointsE then 4 else 0
def feat (x:Word 6):Word 22:=fun i=>mono (termSet (coefficients6 i)) x
def zeros (i:Fin 18):Word 6:=pt (#[7,9,14,18,22,23,24,27,35,41,43,44,45,49,52,54,61,62][i.val]!)
def rows (i:Fin 18):Word 22:=feat (zeros i)
def pivots:Finset (Fin 22):={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18}
def red (k:Fin 22):Word 18:=fun i=>if (#[10101,96834,182364,204486,251957,261888,254200,262143,1464,165120,163893,254714,225771,88117,69665,27030,0,28469,199038,0,0,0][k.val]!:Nat).testBit i.val then 1 else 0
def free:Fin 4↪Fin 22:=⟨fun i=>#[16,19,20,21][i.val]!,by decide⟩
def mat (a:Fin 22) (i:Fin 4):F:=if (#[11,9,9,1,1,8,8,9,6,3,6,12,5,6,10,6,1,4,6,2,4,8][a.val]!:Nat).testBit i.val then 1 else 0
def coeff (c:Word 4):Word 22:=fun a=>∑ i:Fin 4,mat a i*c i
def poly (c:Word 4) (x:Word 6):F:=dot (feat x) (coeff c)
def base (c:Word 4):ℤ := (∑ x∈pointsA,((poly c x).val:ℤ))+3*∑ x∈pointsE,((poly c x).val:ℤ)
def active (b c:Word 4) (x:Word 6):Prop:=poly b x=1 ∨ poly c x=1
instance (b c:Word 4) (x:Word 6):Decidable (active b c x) := by unfold active; infer_instance

theorem square : (∑ x:Word 6,(v x)^2)=304 := by decide +kernel
theorem zeroRows : ∀ i,v (zeros i)=0:=by decide +kernel
theorem masses:∀ x:Word 6,v x=0 ∨ v x=2 ∨ v x=4:=by decide +kernel
theorem vanishing (f:Word 6→F) (d:degreeLE 2 f) (zero:∀ x,v x=0→f x=0):
    ∃ c:Word 4,∀ x,f x=poly c x := by
  obtain ⟨b,h⟩:=coefficient_vector6 f d
  change ∀ x,f x=dot (feat x) b at h
  have z (i:Fin 18):dot (rows i) b=0:=by change dot (feat (zeros i)) b=0; rw [←h]; exact zero _ (zeroRows i)
  obtain ⟨c,eq⟩:=solve rows pivots red (by decide +kernel) free (by decide) b z
  have matrix : ∀ a:Fin 22,∀ j:Fin 4,mat a j=
     (if a∈pivots then ∑ i,red a i*rows i (free j) else if free j=a then 1 else 0):=by decide +kernel
  have E:b=coeff c:=by
    funext a
    rw [eq a]
    simp only [coeff,matrix]
    by_cases t:a∈pivots
    · simp only [t,ite_true]; rw [(by decide : ∀ x:F,-x=x)]
    · simp only [t,ite_false,ite_mul,one_mul,zero_mul]
  exact ⟨c,fun x=>by rw [h,E]; rfl⟩

theorem local_table : ∀ b c:Word 4,base b≤28→base c≤28→base (b+c)≤36 →
    ((pointsA.filter (fun x=>poly b x=1 ∧ poly c x=1)).card > 0) →
    90 < 2*((((pointsA.filter (active b c)).card):ℤ)-1)+80-
        2*(((pointsE.filter (active b c)).card):ℤ) := by decide +kernel
theorem poly_add (b c:Word 4) (x:Word 6):poly (b+c) x=poly b x+poly c x:=by
  have e:coeff (b+c)=coeff b+coeff c:=by
    ext i
    simp only [coeff,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [poly,e,dot_add_right]
  rfl
theorem points : pointsA.card=36 ∧ pointsE.card=10 ∧ Disjoint pointsA pointsE := by decide +kernel
end Binary57.LocalPrices.ThirteenTranslated
