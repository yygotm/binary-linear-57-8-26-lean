import Binary57.NineFrameCount
import Binary57.NineTightPairs
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

noncomputable def activeFrame (z:Word 6):ℤ := if z∈D.goodSupport then 1 else 0
theorem nine_root_totals (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=9)
    (desc:∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val):
    (∑ u,third (D.word 0 u))= -4752 ∧
    (∑ u,second (D.word 0 u))=240 ∧
    (∑ u,timeCount 8 (D.word 0 u))=0 ∧ (∑ u,timeCount 2 (D.word 0 u))=0 := by
  have q0 : D.qBase 0=0:=by simp [qBase,halfBit]
  have z : D.word 0 0=0:=D.coords.map_zero
  have fz:heightParity (D.word 0 0).val=1:=by rw [z]; norm_num [heightParity,height,halfBit]; decide
  have fn (u:Word 2) (ne:u≠0):0≤D.ht 0 u ∧ D.ht 0 u%2=1:=by
    have p:((D.ht 0 u:ℤ):F)=1:=(desc 0 u).trans fz
    have c:= (ZMod.intCast_eq_intCast_iff' _ 1 2).mp (by simpa only [Int.cast_one] using p)
    exact ⟨height_nonneg_word hd ev _ (fun k=>ne (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp k))),by omega⟩
  have t:=D.root_height_sum hk ev ub
  rw [m] at t
  have a:=fn r01 (by decide)
  have b:=fn r10 (by decide)
  have c:=fn r11 (by decide)
  have ht (u:Word 2) (ne:u≠0):height (D.word 0 u).val=1:=by
    change D.ht 0 u=1
    rcases (by decide : ∀ u:Word 2,u≠0→u=r01 ∨ u=r10 ∨ u=r11) u ne with w|w|w <;> rw [w] <;> omega
  have times (u:Word 2) (ne:u≠0):tval (D.word 0 u).val=3:=by
    rw [time_at ev,D.q_descends hk ev ub,q0,ht _ ne]
    decide
  simp only [sum_four,z,third,second,timeCount,D.q_descends hk ev ub,q0,
    times r01 (by decide),times r10 (by decide),times r11 (by decide),
    ht r01 (by decide),ht r10 (by decide),ht r11 (by decide)]
  norm_num [c3,c2,S,scale,tval_zero,height,halfBit]

theorem nine_totals (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (many:3≤(nonsing C).card) :
    let b:=∑ z∈D.frameSites,D.highFrame z
    b≤((nonsing C).card:ℤ)-3 ∧
    Binary60.lines C Finset.univ=34-3*((nonsing C).card:ℤ)+2*b ∧
    2*(∑ x:C,timeCount 8 x)=((nonsing C).card:ℤ)+7-b ∧
    (∑ x:C,timeCount 2 x)=20-b := by
  dsimp only
  let O:Finset (Word 6):=Finset.univ.erase 0
  let F0:=D.frameSites
  have cap:=D.nine_cap42 hk hd ev hf hi br hr m top
  have evl:∀ z,2∣D.aConst z:=(D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inr m) (by omega)).2
  have desc:=D.descend_at_three hk hd ev hf hi top (by omega : delta C≠128) many
  obtain ⟨card,s2,amark⟩:=D.nine_frame_count hk hd ev hf hi br hr m top many
  let off:Int:=∑ z∈O,D.highFrame z
  have outside:∀ z,z∉D.goodSupport→D.highFrame z=0:=by
    intro z n; simp [highFrame,n]
  have ext (f:Word 6→ℤ) (zero:∀ z,z∉D.goodSupport→f z=0):
      (∑ z∈O,f z)=∑ z∈F0,f z := by
    symm
    apply Finset.sum_subset
    · intro z mz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,Finset.mem_univ _⟩
    · intro z mz nz
      exact zero z (fun k=>nz (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,k⟩))
  have hOff:off=∑ z∈F0,D.highFrame z:=ext _ outside
  have U (z:Word 6) (mz:z∈F0):D.activeFrame z=1:=if_pos (Finset.mem_erase.mp mz).2
  have U0 (z:Word 6) (mz:z∉D.goodSupport):D.activeFrame z=0:=if_neg mz
  have nF:(∑ z∈O,D.activeFrame z)=7:=by
    rw [ext _ U0,Finset.sum_congr rfl U,Finset.sum_const,nsmul_eq_mul,card]
    norm_num
  have nQF:(∑ z∈O,D.activeFrame z*((D.qBase z).val:ℤ))=5:=by
    rw [ext _ (fun z nz=>by rw [U0 _ nz,zero_mul]),Finset.sum_congr rfl
      (fun z hz=>show D.activeFrame z*((D.qBase z).val:ℤ)=(D.qBase z).val by rw [U z hz,one_mul])]
    have parts:=Finset.card_filter_add_card_filter_not (s:=F0) (fun z=>D.qBase z=0)
    have n2:(F0.filter (fun z=>D.qBase z=0)).card=2:=s2
    have nc:(F0.filter (fun z=>¬D.qBase z=0)).card=5:=by rw [card,n2] at parts; omega
    have law (z:Word 6):((D.qBase z).val:ℤ)=if D.qBase z≠0 then 1 else 0:=
      (by decide : ∀ a:F,(a.val:ℤ)=if a≠0 then 1 else 0) _
    simp only [law,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,nc]
    norm_num
  have R := D.nine_root_totals hk hd ev (by omega) m desc
  have row (z:Word 6) (mz:z∈O) := D.nine_row_scores hk hd ev (by omega : delta C≠128)
    m cap evl desc z (Finset.mem_erase.mp mz).1
  have rowsA (z:Word 6) (mz:z∈F0) : (D.aConst z:ℤ)=8-2*(D.qBase z).val+2*D.highFrame z :=
    (row z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1,Finset.mem_univ _⟩)).2.2.2 (Finset.mem_erase.mp mz).2
  have eqExt:(∑ z∈F0,((D.qBase z).val:ℤ))=5:=by
    have t:=ext (fun z=>D.activeFrame z*((D.qBase z).val:ℤ)) (fun z nz=>by rw [U0 _ nz,zero_mul])
    rw [nQF,Finset.sum_congr rfl (fun z mz=>show D.activeFrame z*((D.qBase z).val:ℤ)=(D.qBase z).val by
      rw [U z mz,one_mul])] at t
    exact t.symm
  have A: (∑ z∈F0,(D.aConst z:ℤ))=46+2*off := by
    rw [Finset.sum_congr rfl rowsA,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,card,eqExt,←hOff]
    norm_num
  have amark' : (∑ z∈F0,(D.aConst z:ℤ))≤40+2*((nonsing C).card:ℤ) := by exact_mod_cast amark
  have bcap:off≤(nonsing C).card-3:=by omega
  have c3:=D.five_wrap third
  have c2:=D.five_wrap second
  have f8:=D.five_wrap (timeCount 8)
  have f2:=D.five_wrap (timeCount 2)
  change (∑ z∈O,∑ u,third (D.word z u))+(∑ u,third (D.word 0 u))=_ at c3
  change (∑ z∈O,∑ u,second (D.word z u))+(∑ u,second (D.word 0 u))=_ at c2
  change (∑ z∈O,∑ u,timeCount 8 (D.word z u))+(∑ u,timeCount 8 (D.word 0 u))=_ at f8
  change (∑ z∈O,∑ u,timeCount 2 (D.word z u))+(∑ u,timeCount 2 (D.word 0 u))=_ at f2
  have totals:=HyperScores.elliptic_totals D hk ev hf hi br hr; rw [m] at totals
  have sum3:(∑ z∈O,∑ u,third (D.word z u))=576-48*off:=by
    have point (z:Word 6) (mz:z∈O):(∑ u,third (D.word z u))=
       48*D.activeFrame z +48*(D.activeFrame z*(D.qBase z).val)-48*D.highFrame z:=by
      rw [(row z mz).1]
      change 48*D.activeFrame z*(1+(D.qBase z).val)-48*D.highFrame z=_
      ring
    rw [Finset.sum_congr rfl point,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,nF,nQF]
    rfl
  have sum2:(∑ z∈O,∑ u,second (D.word z u))= -112+16*off+32*(∑ x:C,timeCount 8 x):=by
    rw [Finset.sum_congr rfl (fun z mz=>(row z mz).2.1),Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
    change (-16)*(∑ z∈O,D.activeFrame z)+16*off+32*(∑ z∈O,∑ u,timeCount 8 (D.word z u))=_
    rw [R.2.2.1,add_zero] at f8
    rw [nF,f8]
    rfl
  rw [Finset.sum_congr rfl (fun z mz=>(row z mz).2.2.1),Finset.sum_sub_distrib,R.2.2.2,add_zero] at f2
  simp only [mul_assoc,←Finset.mul_sum] at f2
  change 4*(∑ z∈O,D.activeFrame z*((D.qBase z).val:ℤ))-off=_ at f2
  rw [nQF] at f2
  rw [sum3,R.1,totals.1] at c3
  rw [sum2,R.2.1,totals.2] at c2
  rw [←hOff]
  exact ⟨bcap,by omega,by omega,by omega⟩

theorem no_nine_many (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (many:3≤(nonsing C).card):False := by
  obtain ⟨bcap,lines,n8,n2⟩:=D.nine_totals hk hd ev hf hi br hr m top many
  let b:=∑ z∈D.frameSites,D.highFrame z
  change b≤_ at bcap
  change _=34-3*((nonsing C).card:ℤ)+2*b at lines
  change 2*(∑ x:C,timeCount 8 x)=((nonsing C).card:ℤ)+7-b at n8
  change (∑ x:C,timeCount 2 x)=20-b at n2
  have pos:0≤b:=Finset.sum_nonneg (fun z _=>by unfold highFrame; split <;> omega)
  have num:0<∑ x:C,timeCount 8 x:=by omega
  obtain ⟨c,hc⟩ : ∃ c:C,tval c.val=8 := by
    by_contra! h
    have bad:(∑ x:C,timeCount 8 x)=0:=by simp [timeCount,h]
    omega
  have ln:=lines_at_42 hk hd ev hf hi br top c hc
  have n32:=many_twos_at_42 hk hd ev hf hi br (D.nine_cap42 hk hd ev hf hi br hr m top)
    (by omega) c hc
  omega
end Binary57.Chart
