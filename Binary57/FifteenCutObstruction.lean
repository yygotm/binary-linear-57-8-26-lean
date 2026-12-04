import Binary57.Fifteen36Peak
import Binary57.FifteenCutModel
namespace Binary57.LocalPrices.Fifteen36
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 
theorem no_full_fifteen_cut (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=15) (top:∀ x:C,wt x.val≤44)
    (u:Word 6) (nu:u≠0) (qu:D.qBase u=0) (a:D.aConst u=15) : False := by
  obtain ⟨M,mu,q⟩:=D.fifteen_cut_model hk ev hf hi br hr empty m u nu qu a
  have at8:D.layerMass (M.coord (cutU 7))=8:=
    (M.off _ (by decide)).trans (by decide +kernel)
  let N:MassModel D w:=⟨M.coord,fun z nz=>(M.off z nz).trans (model z)⟩
  have s := (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.2 m
  let n (ξ:Word 2) := (D.group (dotHom ξ)).card
  have exact14 (ξ:Word 2) (nz:ξ≠0):n ξ=14:=by
    have leg:n ξ∈[n r01,n r10,n r11]:=by
      rcases (by decide : ∀ ξ:Word 2,ξ≠0→ξ=r01 ∨ ξ=r10 ∨ ξ=r11) ξ nz with z|z|z <;> rw [z] <;> simp
    simpa using s.mem_iff.mp leg
  let z := M.coord (cutU 7)
  have bound (ξ:Word 2) (nz:ξ≠0):D.loss z ξ≤8:=by
    have size:=exact14 ξ nz
    have a:=N.loss_total hk ev hi (by omega) ξ nz
    dsimp only at a
    rw [square] at a
    change 16*(_)=1212-64*(n ξ:ℤ)+(n ξ:ℤ)^2 at a
    rw [size] at a
    have b:=small_cost N hk hd ev hi (by omega) m ξ nz size
    change 24+D.loss z ξ≤_ at b
    omega
  have non:z≠0:=M.coord.map_ne_zero_iff.mpr (by decide)
  have qz:D.qBase z=0:=(q _).trans (by decide)
  have p:=peak_eight D hk hd ev hf hi br hr empty m top z non at8 qz
  have a:=bound r01 (by decide); have b:=bound r10 (by decide); have c:=bound r11 (by decide)
  omega
end Binary57.LocalPrices.Fifteen36
