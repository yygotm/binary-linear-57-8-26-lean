import Binary57.NineOneFibreForm
import Binary57.NineOneGlobalTotals
import Binary57.RadicalPeriodMass
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem root_shift (z:Word 6) (r s:Word 2):D.word z r+D.word 0 s=D.word z (r+s):=by
  change D.coords (z,r)+D.coords (0,s)=D.coords (z,r+s)
  rw [←map_add,Prod.mk_add_mk,add_zero]

theorem outside_zero_derivative
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (c l a b:Word 4→F) (p q:F) (non:p≠0 ∨ q≠0)
    (formula:∀ (y:Word 4) (u:Word 3),
        heightParity (D.word (M.e (bits2 (u 0) 1,y)) ![u 1,u 2]).val=
          ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q 0 u)
    (same:∀ y:Word 4,a y*q+b y*p=0) :
    mass (fun x:C=>heightParity x.val)≤32 := by
  let k:=ThreeFibre.kernel p q 0
  let r:Word 2:=![q,p]
  have nz:r≠0:=by
    intro z
    have a:=congrFun z (0:Fin 2)
    have b:=congrFun z (1:Fin 2)
    change q=0 at a
    change p=0 at b
    exact non.elim (fun e=>e b) (fun e=>e a)
  let u:=D.word 0 r
  have r0:u∈radical C:=by rw [←D.root_range hr]; exact ⟨r,rfl⟩
  have h:=M.nine_one_root_heights hk hd ev br m r nz
  have q0:=singular_radical_of_unbalanced hk ev (by omega : delta C≠128) r0
  have w:=four_height (ev u)
  change 4*D.ht 0 r=(wt u.val:ℤ)-28+2*(halfBit u.val).val at w
  rw [q0,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero,h] at w
  have w32:wt u.val=32:=by omega
  have sing:= (singular_plane hk ev hf hi D hr).1 br
  rw [M.only,Finset.card_singleton,m] at sing
  apply radical32_period_mass hk hd ev hf hi br (by omega) u r0 w32
  intro x
  obtain ⟨⟨z,s⟩,rfl⟩:=D.coords.surjective x
  obtain ⟨⟨a0,y⟩,rfl⟩:=M.e.surjective z
  let az:=a0 0
  let bz:=a0 1
  have eq:a0=bits2 az bz:=by funext i; fin_cases i <;> rfl
  change heightParity (D.word (M.e (a0,y)) s+D.word 0 r).val=
    heightParity (D.word (M.e (a0,y)) s).val
  rw [eq,root_shift]
  rcases Binary60.Low.bitCases bz with b0|b1
  · rw [b0]
    have ab:bits2 az 0=0 ∨ bits2 az 0=xy:=
      (by decide : ∀ a:F,bits2 a 0=0 ∨ bits2 a 0=xy ) az
    rw [M.parity _ _ ab,M.parity _ _ ab]
  · rw [b1]
    let X:Word 3:=![az,s 0,s 1]
    have R:(![X 1,X 2]:Word 2)=s:=by funext i; fin_cases i <;> rfl
    have K:(![(X+k) 1,(X+k) 2]:Word 2)=s+r:=by funext i; fin_cases i <;> rfl
    have H:=formula y X
    change heightParity (D.word (M.e (bits2 az 1,y)) ![X 1,X 2]).val=_ at H
    rw [R] at H
    have H':=formula y (X+k)
    have a1:(X+k) 0=az:=by change az+0=az; rw [add_zero]
    rw [a1,K] at H'
    rw [H,H']
    have t:=ThreeFibre.value_period (c y) (hyp4 y+l y) (a y) (b y) p q 0 X
    change ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q 0 (X+k)=
        ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q 0 X+
        (ThreeFibre.value (c y) (hyp4 y+l y) (a y) (b y) p q 0 k+c y) at t
    simp only [show k=ThreeFibre.kernel p q 0 from rfl,ThreeFibre.value_kernel,mul_zero,zero_mul,zero_add,add_zero,same] at t
    exact t

end Binary57.Chart.OneProjection
