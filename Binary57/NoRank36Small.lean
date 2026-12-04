import Binary57.Rank36Meaning
import Binary57.Rank36Cost11N10
import Binary57.Rank36Cost11N14
import Binary57.Rank36Cost11N18
import Binary57.Rank36Cost13N12
import Binary57.Rank36Cost13N16
import Binary57.HeightEightSplit
import Binary57.LargeFrequencies
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1650000

private theorem zeros11 : ∀ i,
    let x:=rankSlice 5 (Rank11.zeros i,rankBase 5)
    x≠0 ∧ cutMass 5 x=0 := by decide +kernel
private theorem zeros13 : ∀ i,
    let x:=rankSlice 6 (Rank13.zeros i,rankBase 6)
    x≠0 ∧ cutMass 6 x=0 := by decide +kernel
private theorem const13 :
    ∀ i:Fin 32,∀ n:Fin 17,n.val=12 ∨ n.val=16→
      poly (mask16 (Rank13.form i)) 0=(originParity 6 n.val:F)→
      originOK 6 n.val (Rank13.form i) := by decide +kernel

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem no_rank36_small (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤44) (h:ℕ) (low:4≤h) (high:h≤6) (m:D.nConst=2*h+1)
    (hs:D.markSum≠0) (mg:mass (D.auxG h)=36) : False := by
  obtain ⟨lo,M,at8,z,_⟩:=D.cut_mass_model hk hd ev br hr hf hi empty h low (by omega) m hs mg
  have ne:M.coord (cutU h)≠0:=M.coord.map_ne_zero_iff.mpr
    (by interval_cases h <;> decide)
  obtain ⟨ξ,nξ,min3,max5⟩:=D.split_eight_fibre hk hd ev (by omega) top _ ne at8 (z high)
  rw [show cutU h=pt 1 from if_neg (by omega)] at min3 max5
  let n:ℕ:=(D.group (dotHom ξ)).card
  have freqs:=D.large_frequency hk hd ev hf hi br hr empty (by omega)
  have freqCases:ξ=r01 ∨ ξ=r10 ∨ ξ=r11:=
    (by decide : ∀ ξ:Word 2,ξ≠0→ξ=r01 ∨ ξ=r10 ∨ ξ=r11) ξ nξ
  let sizes:List ℕ:=[(D.group (dotHom r01)).card,(D.group (dotHom r10)).card,(D.group (dotHom r11)).card]
  have belongs:n∈sizes:=by unfold n sizes; rcases freqCases with rfl|rfl|rfl <;> simp
  have n11 (hh:h=5):n=10 ∨ n=14 ∨ n=18:=by
    obtain p|p:=freqs.2.1 (by omega)
    · have a:(n∈[18,18,10]):=p.mem_iff.mp belongs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with a|a|a
      · exact Or.inr (Or.inr a)
      · exact Or.inr (Or.inr a)
      · exact Or.inl a
    · have a:(n∈[18,14,14]):=p.mem_iff.mp belongs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with a|a|a
      · exact Or.inr (Or.inr a)
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inl a)
  have n13 (hh:h=6):n=12 ∨ n=16:=by
    have p:=freqs.2.2.1 (by omega)
    have a:(n∈[16,16,12]):=p.mem_iff.mp belongs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with a|a|a
    · exact Or.inr a
    · exact Or.inr a
    · exact Or.inl a
  have atleast:2*h≤n:=by
    rcases (show h=5 ∨ h=6 by omega) with rfl|rfl
    · have p:=n11 rfl; omega
    · have p:=n13 rfl; omega
  have origin:=origin36 M hk ev (by omega) m ξ nξ n atleast rfl
  obtain ⟨A⟩:=fit M hk hd ev hi (by omega) (rankSlice h) (rankBase h) ξ nξ
    (fun x _=>height36_even h lo high x) (height36_odd h lo high)
  have exclusion {b:ℕ} (form:A.coeff=mask16 b) (R:ScalarRecord) (bound:ℤ)
      (ok:scalarOK R.table (rankRows h n b) (n:ℤ) R.char bound)
      (rows:∀ j:Fin 63,rankActualParity h n b j=(rankRows h n b j).parity)
      (strict:4*(if h=5 then (295:ℤ) else 300)-64*n+(n:ℤ)^2<16*bound) : False := by
    have floor:=rank36_price M A lo high rfl form origin min3 max5 R bound ok rows
    have total:=M.loss_total hk ev hi (by omega) ξ nξ
    dsimp only at total
    rw [height36_square h lo high] at total
    change 16*(∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=
      4*(if h=5 then (295:ℤ) else 300)-64*n+(n:ℤ)^2 at total
    omega
  rcases (show h=5 ∨ h=6 by omega) with rfl|rfl
  · obtain ⟨i,b⟩:=Rank11.complete A.coeff (fun j=>by
      have z:=zeros11 j
      have t:=A.nonnegative (rankSlice 5 (Rank11.zeros j,rankBase 5)) z.1
      rw [z.2] at t
      have p:=A.even_coeff (Rank11.zeros j)
      rw [le_antisymm t.2 t.1,Int.cast_zero] at p
      exact p.symm)
    rcases n11 rfl with size|size|size
    · obtain ⟨R,ok,rows⟩:=Rank11N10.certificate i (fun no=>by omega)
      exact exclusion b R 41 (by rw [size]; exact ok) (by rw [size]; exact rows) (by rw [size]; decide)
    · obtain ⟨R,ok,rows⟩:=Rank11N14.certificate i (fun no=>by omega)
      exact exclusion b R 31 (by rw [size]; exact ok) (by rw [size]; exact rows) (by rw [size]; decide)
    · obtain ⟨R,ok,rows⟩:=Rank11N18.certificate i (fun no=>by omega)
      exact exclusion b R 23 (by rw [size]; exact ok) (by rw [size]; exact rows) (by rw [size]; decide)
  · obtain ⟨i,b⟩:=Rank13.complete A.coeff (fun j=>by
      have z:=zeros13 j
      have t:=A.nonnegative (rankSlice 6 (Rank13.zeros j,rankBase 6)) z.1
      rw [z.2] at t
      have p:=A.even_coeff (Rank13.zeros j)
      rw [le_antisymm t.2 t.1,Int.cast_zero] at p
      exact p.symm)
    have p:=A.even_coeff (0:Word 5)
    have r:rankSlice 6 (0,rankBase 6)=0:=by decide
    have j:A.half 0=D.halfMass (M.coord 0) ξ:=by
       
      exact A.half_zero
    rw [r,j,b,origin] at p
    rcases n13 rfl with size|size
    · have o:=const13 i 12 (Or.inl rfl) (by rw [size] at p; exact p.symm)
      obtain ⟨R,ok,rows⟩:=Rank13N12.certificate i o
      exact exclusion b R 37 (by rw [size]; exact ok) (by rw [size]; exact rows) (by rw [size]; decide)
    · have o:=const13 i 16 (Or.inr rfl) (by rw [size] at p; exact p.symm)
      obtain ⟨R,ok,rows⟩:=Rank13N16.certificate i o
      exact exclusion b R 28 (by rw [size]; exact ok) (by rw [size]; exact rows) (by rw [size]; decide)
end Binary57.LocalPrices
