import Binary57.NineOnePairMarginals
import Binary57.NineOneModeTable
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks NineOneModes
open Binary57.NineOneAggregate (OutsideChart)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem scalar_pair_product : ∀ a b:Fin 9,
    (a.val:ℤ)*b.val=
      2*((a.val*b.val/2:ℕ):ℤ)+(a.val%2:ℕ)*(b.val%2:ℕ) := by decide +kernel

theorem scalar_pair_cube : ∀ a b:Fin 9,
    (a.val:ℤ)*b.val*((a.val:ℤ)+b.val-2)=
      ((a.val*b.val*(a.val+b.val-2):ℕ):ℤ) := by decide +kernel

private theorem pair_odd_sum {c:C} {j:Fin 57} (T:RealizedPairs C c j)
    (P:Finset C) (sub:P⊆(Binary58.half C j).erase 0) :
    (dOdd P T.table:ℤ)=∑ x∈P,bitOdd x.val*bitOdd (x+c).val := by
  unfold dOdd
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Nat.cast_mul,Int.natCast_mod,Nat.cast_ofNat,bitOdd]
  exact T.pair_values x (sub hx) (fun a b=>(a%2)*(b%2)) (fun _ _=>mul_comm _ _)

private theorem mode_pair_product {c:C} {j:Fin 57} (T:RealizedPairs C c j)
    (P:Finset C) (sub:P⊆(Binary58.half C j).erase 0) :
    (∑ x∈P,tval x.val*tval (x+c).val)=
      2*(firstProducts P T.table:ℤ)+(dOdd P T.table:ℤ) := by
  have e (x:C) (hx:x∈P):
      tval x.val*tval (x+c).val=
        2*(((T.table x).low*(T.table x).high/2:ℕ):ℤ)+
          ((((T.table x).low%2)*((T.table x).high%2):ℕ):ℤ) := by
    let t:=T.table x
    have l:t.low<9:=t.small.trans_lt (by decide)
    let a:Fin 9:=⟨t.low,l⟩
    let b:Fin 9:=⟨t.high,Nat.lt_succ_of_le t.cap⟩
    have n:=scalar_pair_product a b
    change (t.low:ℤ)*t.high=2*((t.low*t.high/2:ℕ):ℤ)+
      ((t.low%2:ℕ):ℤ)*((t.high%2:ℕ):ℤ) at n
    have f:=T.pair_values x (sub hx) (fun a b:ℤ=>a*b) (fun _ _=>mul_comm _ _)
    change (t.low:ℤ)*t.high=tval x.val*tval (x+c).val at f
    rw [←f,n,Nat.cast_mul]
  calc
    _ = ∑ x∈P,(2*(((T.table x).low*(T.table x).high/2:ℕ):ℤ)+
        ((((T.table x).low%2)*((T.table x).high%2):ℕ):ℤ)) := Finset.sum_congr rfl e
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,firstProducts,dOdd,Nat.cast_sum]

private theorem mode_pair_cube {c:C} {j:Fin 57} (T:RealizedPairs C c j)
    (P:Finset C) (sub:P⊆(Binary58.half C j).erase 0) :
    (cubeSum P T.table:ℤ)=∑ x∈P,tval x.val*tval (x+c).val*(tval x.val+tval (x+c).val-2) := by
  rw [cubeSum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  let t:=T.table x
  let a:Fin 9:=⟨t.low,t.small.trans_lt (by decide)⟩
  let b:Fin 9:=⟨t.high,Nat.lt_succ_of_le t.cap⟩
  have g:=scalar_pair_cube a b
  have f:=T.pair_values x (sub hx) (fun a b:ℤ=>a*b*(a+b-2)) (fun _ _=>by ring)
  exact g.symm.trans f

theorem repr_subset (p j:Fin 57) (k:F) :
    reprSide (C:=C) k p j⊆(Binary58.half C j).erase 0 :=
  Finset.filter_subset _ _

theorem no_nine_spectrum (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap42:∀ x:C,wt x.val≤42)
    (spec:spectrumList C∈spectra) : False := by
  let A:=spectrumList C
  have index (i:Fin 9):((A[i.val]!:ℕ):ℤ)=spectrumCount C i.val:=by
    rw [getElem!_pos A i.val (by simp [A,spectrumList])]
    change (((List.ofFn (fun i:Fin 9=>(spectrumCount C i.val).toNat))[i.val]'(by simp):ℕ):ℤ)=_
    rw [List.getElem_ofFn,Int.toNat_of_nonneg (sCount_nonneg _)]
  have e8:0<spectrumCount C 8:=by
    have f:∀ a∈spectra,0<a[8]!:=by decide +kernel
    have p:=f A spec
    have m:=index 8
    change (A[8]!:ℤ)=spectrumCount C 8 at m
    omega
  obtain ⟨c,nc,c8⟩:∃ c:C,c≠0 ∧ tval c.val=8:=by
    by_contra! h
    have s:spectrumCount C 8=0:=Finset.sum_eq_zero (fun x hx=>by
      unfold indexCount
      rw [if_neg (by simpa using h x (Finset.mem_erase.mp hx).1)])
    omega
  have w42:wt c.val=42:=by
    have e:=weight_t (ev c)
    change (wt c.val:ℤ)=26+2*tval c.val at e
    omega
  obtain ⟨cp,_,cq,_,h⟩:=M.peak_inside hk hd ev hf hi br hr m six c w42
  obtain ⟨d,dp,dc⟩:=M.peak_transverse hk hd ev hf hi br hr m six c w42
  obtain ⟨j,on⟩:=active_bit nc
  obtain ⟨T⟩:=pair_realized hd ev cap42 c j on (h j on)
  let I:Finset C:=reprSide 0 M.G.p j
  let O:Finset C:=reprSide 1 M.G.p j
  let H:=T.table
  let L:Finset C:=(Binary58.half C j).erase 0
  have sum_parts (f:C→ℤ):(∑ x∈I,f x)+(∑ x∈O,f x)=∑ x∈L,f x:=by
    have h:=Finset.sum_filter_add_sum_filter_not L (fun x:C=>x.val M.G.p=0) f
    have eq:L.filter (fun x:C=>¬x.val M.G.p=0)=O:=by
      ext x
      simp only [O,reprSide,Finset.mem_filter,L]
      exact and_congr_right fun _=>(by decide : ∀ b:F,b≠0↔b=1) _
    rw [eq] at h
    exact h
  have B (k:F):
      (dOdd (reprSide k M.G.p j) H:ℤ)=if k=0 then 16 else 8 := by
    have h:=M.both_odd_by_section hk ev br c cp cq d dp dc j on k
    exact (pair_odd_sum T (reprSide k M.G.p j) (repr_subset M.G.p j k)).trans h
  have BI:(dOdd I H:ℤ)=16:=B 0
  have BO:(dOdd O H:ℤ)=8:=B 1
  have sumP: firstProducts I H+firstProducts O H=32 := by
    have e:=sum_parts (fun x=>tval x.val*tval (x+c).val)
    rw [mode_pair_product T I (repr_subset M.G.p j 0),mode_pair_product T O (repr_subset M.G.p j 1),BI,BO] at e
    have p:=(pair_moments hk hf hi ev c j on).1
    change (∑ x∈L,tval x.val*tval (x+c).val)=240-19*tval c.val at p
    rw [p,c8] at e
    change 2*(firstProducts I H:ℤ)+16+(2*(firstProducts O H:ℤ)+8)=240-19*8 at e
    omega
  have cubeE: (cubeSum I H:ℤ)+cubeSum O H=
      -136+8*(Binary60.lines C Finset.univ)-32*Binary60.lines C (Binary58.outside c.val) := by
    rw [mode_pair_cube T I (repr_subset M.G.p j 0),mode_pair_cube T O (repr_subset M.G.p j 1),sum_parts]
    have e:=(local_inequality hk hd hf hi ev c j on).1
    change (∑ x∈L,tval x.val*tval (x+c).val*(tval x.val+tval (x+c).val-2))=_ at e
    dsimp only at e
    rw [c8] at e
    linarith only [e]
  have k: ((cubes A:ℕ):ℤ)=6117-24*Binary60.lines C Finset.univ:=by
    unfold cubes
    rw [←(show (List.finRange 9).map Fin.val=List.range 9 by decide),List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Function.comp_apply,index]
    rw [weighted_spectrum hd cap42 (fun a:ℤ=>a^3)]
    exact (shifted_nonzero hk hf hi ev).2.2
  have limitE:(limit A:ℤ)= -136+8*(Binary60.lines C Finset.univ) := by
    have b:=lines_at_42 hk hd ev hf hi br (fun x=>(cap42 x).trans (by decide)) c c8
    unfold limit
    omega
  have cum:cubeSum I H+cubeSum O H≤limit A:=by
    have p:=Binary60.lines_nonneg C (Binary58.outside c.val)
    omega
  have rem:(limit A-cubeSum I H-cubeSum O H)%32=0:=by omega
  obtain ⟨a,b⟩:=actual_marginals M T S hk hd ev hf hi br hr m six cap42 cp on c8
  have one:=counts_realize I H _ a 0 16 (limit A) (by omega) (by omega) (by omega)
  have two:=counts_realize O H _ b 1 8 (limit A) (by omega) (by omega) (by omega)
  obtain ⟨x,y,z⟩:=pair_modes_moments M T hk ev cp w42 on
  exact exclusions A spec _ _ one two sumP (decide_eq_true ⟨cum,by omega,x.1,x.2,y.1,y.2,z.1,z.2⟩)

end Binary57.Chart.OneProjection
