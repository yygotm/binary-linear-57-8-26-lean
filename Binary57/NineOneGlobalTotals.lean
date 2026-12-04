import Binary57.NineOneRootHeights
import Binary57.HeightLayers
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

include M in
theorem global_totals (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) :
    let U:=Finset.univ.erase (0:C)
    (∑ x∈U,if halfBit x.val=0 then height x.val else 0)=35 ∧
    (∑ x∈U,if halfBit x.val=1 then height x.val else 0)=76 ∧
    (∑ x∈U,(height x.val)^2)=223 := by
  dsimp only
  let U:=Finset.univ.erase (0:C)
  let H (x:C):ℤ:=height x.val
  let S (x:C):ℤ:=if halfBit x.val=0 then H x else 0
  let P (x:C):ℤ:=if halfBit x.val=1 then H x else 0
  have sz:=singular_plane hk ev hf hi D hr
  have sing:= sz.1 br
  rw [M.only,Finset.card_singleton,m] at sing
  have s:(∑ x∈U,S x)=35:=by
    change singularTotal C=35
    omega
  have q0:H 0= -7:=by simp [H,height,halfBit]
  have cut (f:C→ℤ):(∑ x∈U,f x)+f 0=∑ x:C,f x:=Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hs:=total_height hk hf hi ev
  rw [br,←cut H,q0] at hs
  have hsum:(∑ x∈U,H x)=111:=by omega
  have e (x:C):S x+P x=H x:=by
    rcases Binary60.Low.bitCases (halfBit x.val) with r|r <;> simp [S,P,r]
  have a:=Finset.sum_congr (s₁:=U) rfl (fun x _=>e x)
  rw [Finset.sum_add_distrib,s,hsum] at a
  refine ⟨s,?_,?_⟩
  · change (∑ x∈U,P x)=76
    omega
  have each (x:C):(tval x.val)^2=4*(H x)^2+4*S x+bitOdd x.val:=by
    have o:=odd_sign ev x
    change 2*bitOdd x.val=1+sign (halfBit x.val) at o
    have ht:=t_split (ev x)
    change tval x.val=2*H x+bitOdd x.val at ht
    rw [ht]
    rcases Binary60.Low.bitCases (halfBit x.val) with z|z
    · rw [z,show sign (0:F)=1 by decide] at o
      have e:bitOdd x.val=1:=by omega
      simp only [S,z,ite_true,e]
      ring
    · rw [z,show sign (1:F)= -1 by decide] at o
      have e:bitOdd x.val=0:=by omega
      simp only [S,z,one_ne_zero,ite_false,e]
      ring
  have eq:=Finset.sum_congr (s₁:=U) rfl (fun x _=>each x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,s] at eq
  have sq: (∑ x∈U,(tval x.val)^2)=1143:=(shifted_nonzero hk hf hi ev).2.1
  have odd: (∑ x∈U,bitOdd x.val)=111:=by
    have a:=bitOdd_sum ev
    rw [←cut (fun x=>bitOdd x.val),br,show bitOdd (0:C).val=1 by change bitOdd (0:Word 57)=1; decide] at a
    omega
  rw [sq,odd] at eq
  change (∑ x∈U,(H x)^2)=223
  omega
end Binary57.Chart.OneProjection
