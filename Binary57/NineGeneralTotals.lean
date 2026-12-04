import Binary57.NineScoreTotals
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def nSing : ℕ:=(D.frameSites.filter (fun y=>D.qBase y=0)).card
noncomputable def nNon : ℕ:=(D.frameSites.filter (fun y=>D.qBase y=1)).card
noncomputable def bHigh : ℤ:=∑ y∈D.frameSites,D.highFrame y

theorem nine_general_totals (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (two:(nonsing C).card=2)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val) :
    (∑ y∈D.frameSites,(D.aConst y:ℤ))=8*(D.nSing:ℤ)+6*(D.nNon:ℤ)+2*D.bHigh ∧
    Binary60.lines C Finset.univ=52-2*(D.nSing:ℤ)-4*(D.nNon:ℤ)+2*D.bHigh ∧
    2*(∑ x:C,timeCount 8 x)=2+(D.nSing:ℤ)+(D.nNon:ℤ)-D.bHigh := by
  let O:Finset (Word 6):=Finset.univ.erase 0
  let F0:=D.frameSites
  have cap:=D.nine_cap42 hk hd ev hf hi br hr m top
  have evl:∀ z,2∣D.aConst z:=(D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inr m) (by omega)).2
  have total:F0.card=D.nSing+D.nNon:=by
    unfold nSing nNon
    have e:(D.frameSites.filter (fun x=>D.qBase x=1))=
      D.frameSites.filter (fun x=>D.qBase x≠0):=by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _=>(by decide : ∀ b:F,b=1 ↔ b≠0) _)
    rw [e,Finset.card_filter_add_card_filter_not]
  have ext (f:Word 6→ℤ) (zero:∀ z,z∉D.goodSupport→f z=0):
      (∑ z∈O,f z)=∑ z∈F0,f z := by
    symm
    apply Finset.sum_subset
    · intro z mz; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,Finset.mem_univ _⟩
    · intro z mz nz
      exact zero z (fun k=>nz (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,k⟩))
  have hOff:(∑ z∈O,D.highFrame z)=D.bHigh:=ext _ (fun z n=>by simp [highFrame,n])
  have U (z:Word 6) (mz:z∈F0):D.activeFrame z=1:=if_pos (Finset.mem_erase.mp mz).2
  have U0 (z:Word 6) (nz:z∉D.goodSupport):D.activeFrame z=0:=if_neg nz
  have nF:(∑ z∈O,D.activeFrame z)=(D.nSing:ℤ)+D.nNon:=by
    rw [ext _ U0,Finset.sum_congr rfl U,Finset.sum_const,nsmul_eq_mul,total]
    simp
  have nQ:(∑ z∈F0,((D.qBase z).val:ℤ))=(D.nNon:ℤ):=by
    have law (x:Word 6):((D.qBase x).val:ℤ)=if D.qBase x=1 then 1 else 0:=
      (by decide : ∀ b:F,(b.val:ℤ)=if b=1 then 1 else 0) _
    simp only [law,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,nNon,F0]
  have nQF:(∑ z∈O,D.activeFrame z*((D.qBase z).val:ℤ))=(D.nNon:ℤ):=by
    rw [ext _ (fun z nz=>by rw [U0 z nz,zero_mul]),Finset.sum_congr rfl
      (fun z hz=>show D.activeFrame z*((D.qBase z).val:ℤ)=(D.qBase z).val by rw [U z hz,one_mul]),nQ]
  have row (z:Word 6) (mz:z∈O) := D.nine_row_scores hk hd ev (by omega : delta C≠128)
    m cap evl desc z (Finset.mem_erase.mp mz).1
  have rowsA (z:Word 6) (mz:z∈F0) : (D.aConst z:ℤ)=8-2*(D.qBase z).val+2*D.highFrame z :=
    (row z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,Finset.mem_univ _⟩)).2.2.2 (Finset.mem_erase.mp mz).2
  refine ⟨?_,?_⟩
  · rw [Finset.sum_congr rfl rowsA,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,total,nQ]
    change (((D.nSing+D.nNon:ℕ):ℤ)*8-2*(D.nNon:ℤ))+2*D.bHigh=_
    push_cast
    ring
  have roots:=D.nine_root_totals hk hd ev (by omega) m desc
  have c3:=D.five_wrap third
  have c2:=D.five_wrap second
  have f8:=D.five_wrap (timeCount 8)
  change (∑ z∈O,∑ u,third (D.word z u))+(∑ u,third (D.word 0 u))=_ at c3
  change (∑ z∈O,∑ u,second (D.word z u))+(∑ u,second (D.word 0 u))=_ at c2
  change (∑ z∈O,∑ u,timeCount 8 (D.word z u))+(∑ u,timeCount 8 (D.word 0 u))=_ at f8
  have totals:=HyperScores.elliptic_totals D hk ev hf hi br hr
  rw [m,two] at totals
  have sum3:(∑ z∈O,∑ u,third (D.word z u))=
      48*((D.nSing:ℤ)+D.nNon)+48*(D.nNon:ℤ)-48*D.bHigh:=by
    have point (z:Word 6) (mz:z∈O):(∑ u,third (D.word z u))=
       48*D.activeFrame z +48*(D.activeFrame z*(D.qBase z).val)-48*D.highFrame z:=by
      rw [(row z mz).1]
      change 48*D.activeFrame z*(1+(D.qBase z).val)-48*D.highFrame z=_
      ring
    rw [Finset.sum_congr rfl point,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,nF,nQF,hOff]
  have sum2:(∑ z∈O,∑ u,second (D.word z u))=
      -16*((D.nSing:ℤ)+D.nNon)+16*D.bHigh+32*(∑ x:C,timeCount 8 x):=by
    rw [Finset.sum_congr rfl (fun z mz=>(row z mz).2.1),Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
    change (-16)*(∑ z∈O,D.activeFrame z)+16*(∑ z∈O,D.highFrame z)+32*(∑ z∈O,∑ u,timeCount 8 (D.word z u))=_
    rw [roots.2.2.1,add_zero] at f8
    rw [nF,hOff,f8]
  rw [sum3,roots.1,totals.1] at c3
  rw [sum2,roots.2.1,totals.2] at c2
  constructor <;> omega
end Binary57.Chart
