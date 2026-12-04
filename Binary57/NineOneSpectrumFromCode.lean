import Binary57.NineOneTParity
import Binary57.NineOneStatsCoeffs
import Binary57.FiveEllipticDescent
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem spectrum_data (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42)
    (b11:11≤Binary60.lines C Finset.univ) (period:Bool)
    (per:period=true→CodeArithmetic.mass (fun x:C=>heightParity x.val)≤32) :
    (spectrumCount C 8).toNat<5 ∧
    distribution period S.d (spectrumCount C 8).toNat (outsideTotals S)=some (spectrumList C) := by
  let x:=outsideTotals S
  let E:ℕ:=(spectrumCount C 8).toNat
  let a (i:Fin 9):ℤ:=spectrumCount C i.val
  have hE:(E:ℤ)=a 8:=Int.toNat_of_nonneg (sCount_nonneg 8)
  have nA(i:Fin 9):0≤a i:=sCount_nonneg i.val
  obtain ⟨Os,Op,O3s,O3p,O4,Osq⟩:=M.outside_nonzero_stat S hk hd ev br
  change _=(x.singOdd:ℤ) at Os
  change _=(x.otherOdd:ℤ) at Op
  have os:=M.inside_root_odd hk hd ev br m six cap 0
  have op:=M.inside_root_odd hk hd ev br m six cap 1
  rw [if_pos rfl] at os
  rw [if_neg one_ne_zero] at op
  have n3s:=M.inside_no_three hk hd ev br m six cap 0
  have n3p:=M.inside_no_three hk hd ev br m six cap 1
  obtain ⟨sqI,_,EI⟩:=M.inside_quadratic S hk hd ev hf hi br hr m six cap
  have f0 (w:Fin 16):numHeight (S.h w) 4=0:=by
    have ne (b:F) (r:Word 2):(S.h w b r).val≠4:=by have k:=S.cap w b r; omega
    simp only [numHeight,ne,ite_false,Finset.sum_const_zero]
  have f4:x.fours=0:=by
    rw [S.outside_expansion.2.2.2.2.1]
    simp only [f0,Finset.sum_const_zero]
  rw [f4,Nat.cast_zero] at O4
  have eqI:M.insideFortyTwo=E:=by
    have k:=M.weight_frequency_split ev 8
    rw [←four_height_count ev cap,O4,add_zero] at k
    exact k.trans hE.symm
  have capE:E<5:=by omega
  have square: x.square+71+8*E=223:=by
    have s:=M.section_zero_sum (fun z:C=>(height z.val)^2)
    have z: (∑ z∈Finset.univ.erase (0:C),(height z.val)^2)=223:=
      (M.global_totals hk ev hf hi br hr m).2.2
    change M.sectionSum 0 (nonzeroStat (fun z:C=>(height z.val)^2))+
      M.sectionSum 1 (nonzeroStat (fun z:C=>(height z.val)^2))=_ at s
    rw [sqI,Osq,z,eqI] at s
    change 71+8*(E:ℤ)+(x.square:ℤ)=223 at s
    have e:(x.square:ℤ)+71+8*(E:ℤ)=223:=by linarith only [s]
    exact_mod_cast e
  have gap:x.gap4=(if S.d=1 then 2 else 0):=S.outside_expansion.2.2.2.2.2.2.trans S.gap4
  have sum_chart {g:C→ℤ} (j:ℤ→ℤ)
      (h:∀ z:C,z≠0→g z=j (tval z.val)):
      M.sectionSum 0 (nonzeroStat g)+M.sectionSum 1 (nonzeroStat g)=∑ i:Fin 9,a i*j i.val := by
    have e:=M.section_zero_sum g
    change M.sectionSum 0 (nonzeroStat g)+M.sectionSum 1 (nonzeroStat g)=_ at e
    unfold a
    rw [e,weighted_spectrum hd cap j]
    exact Finset.sum_congr rfl (fun z hz=>h z (Finset.mem_erase.mp hz).1)
  have oddT (q:F):
      M.sectionSum 0 (nonzeroStat (bitStat q oddHeight))+
      M.sectionSum 1 (nonzeroStat (bitStat q oddHeight))=
      ∑ i:Fin 9,a i*oddWeight q i.val := by
    apply sum_chart (oddWeight q)
    intro z _
    rw [bitStat,oddHeight,(tParity_height ev z).2,oddWeight]
    have k:halfBit z.val=q ↔ ((halfBit z.val).val:ℤ)=q.val := by
      exact ⟨fun h=>by rw [h],fun h=>(ZMod.val_injective 2) (by exact_mod_cast h)⟩
    simp only [←(tParity_height ev z).1,←k]
  have highT (q:F):
      M.sectionSum 0 (nonzeroStat (bitStat q (heightCount 3)))+
      M.sectionSum 1 (nonzeroStat (bitStat q (heightCount 3)))=
      ∑ i:Fin 9,a i*threeWeight q i.val := by
    apply sum_chart (threeWeight q)
    intro z _
    rw [bitStat,heightCount,(tParity_height ev z).2,threeWeight,ite_and]
    have k:halfBit z.val=q ↔ ((halfBit z.val).val:ℤ)=q.val := by
      exact ⟨fun h=>by rw [h],fun h=>(ZMod.val_injective 2) (by exact_mod_cast h)⟩
    simp only [←(tParity_height ev z).1,←k]
  have h0:a 3+a 7=3+x.singOdd:=
    (oddWeight0 a).symm.trans ((oddT 0).symm.trans (congrArg₂ (·+·) os Os))
  have h1:a 2+a 6=4+x.otherOdd:=
    (oddWeight1 a).symm.trans ((oddT 1).symm.trans (congrArg₂ (·+·) op Op))
  have h2:a 6=x.otherThree:=by
    have f: M.sectionSum 1 (nonzeroStat (bitStat 1 (heightCount 3)))=(x.otherThree:ℤ):=O3p
    exact (threeWeight1 a).symm.trans ((highT 1).symm.trans
      ((congrArg₂ (·+·) n3p f).trans (zero_add _)))
  have h3:a 7=x.singThree:=by
    have f: M.sectionSum 1 (nonzeroStat (bitStat 0 (heightCount 3)))=(x.singThree:ℤ):=O3s
    exact (threeWeight0 a).symm.trans ((highT 0).symm.trans
      ((congrArg₂ (·+·) n3s f).trans (zero_add _)))
  have sumTotal (q:F):
      (∑ z∈Finset.univ.erase (0:C),if halfBit z.val=q then height z.val else 0)
      =∑ i:Fin 9,a i*totalWeight q i.val := by
    unfold a
    rw [weighted_spectrum hd cap]
    apply Finset.sum_congr rfl
    intro z _
    have k:halfBit z.val=q ↔ ((halfBit z.val).val:ℤ)=q.val := by
      exact ⟨fun h=>by rw [h],fun h=>(ZMod.val_injective 2) (by exact_mod_cast h)⟩
    simp only [totalWeight,←(tParity_height ev z).1,←k,(tParity_height ev z).2]
  have totals:=M.global_totals hk ev hf hi br hr m
  have t0:a 3+2*a 5+3*a 7=35:=(totalWeight0 a).symm.trans ((sumTotal 0).symm.trans totals.1)
  have t1:a 2+2*a 4+3*a 6+4*a 8=76:=(totalWeight1 a).symm.trans ((sumTotal 1).symm.trans totals.2.1)
  have O: (∑ z∈Finset.univ.erase (0:C), tval z.val%2)=111:=by
    have z:=Finset.sum_erase_add (s:=Finset.univ) (fun z:C=>bitOdd z.val) (Finset.mem_univ 0)
    rw [bitOdd_sum ev,br,show bitOdd (0:C).val=1 by change bitOdd (0:Word 57)=1; decide] at z
    unfold bitOdd at z
    omega
  have o:a 1+a 3+a 5+a 7=111:=(oddCount_sum a).symm.trans ((weighted_spectrum hd cap (fun t=>t%2)).trans O)
  have all:=weighted_spectrum hd cap (fun _=>1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ (0:C)),
    Finset.card_univ,card8 hk,mul_one] at all
  have total:a 0+a 2+a 4+a 6+a 8=144:=by
    have e: (∑ i:Fin 9,a i)=255:=all
    rw [full_hist_sum,o] at e
    omega
  have c:=weighted_spectrum hd cap (fun t=>t^3)
  have hit: (∑ i:Fin 9,a i*(i.val:ℤ)^3)=6117-24*(Binary60.lines C Finset.univ) :=
    c.trans (shifted_nonzero hk hf hi ev).2.2
  have h25 (e:0<E):25≤Binary60.lines C Finset.univ := by
    have n:0<spectrumCount C 8:=by omega
    obtain ⟨z,hz,z8⟩:∃ z∈Finset.univ.erase (0:C),tval z.val=8 := by
      by_contra! k
      have l:spectrumCount C 8=0:=Finset.sum_eq_zero (fun z hz=>by
        unfold indexCount
        rw [if_neg (by simpa using k z hz)])
      omega
    exact lines_at_42 hk hd ev hf hi br (fun y=>(cap y).trans (by decide)) z z8
  have oddmass (p:period=true):3+x.singOdd+(4+x.otherOdd)+1≤32 := by
    let f (x:C):ℤ:=(heightParity x.val).val
    have h (x:C):f x=oddHeight x:=ZMod.val_intCast _
    have z:f 0=1:=by change ((heightParity (0:Word 57)).val:ℤ)=1; decide
    have k:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
    have massCast:(CodeArithmetic.mass (fun x:C=>heightParity x.val):ℤ)=∑ x:C,f x:=Nat.cast_sum _ _
    rw [←massCast] at k
    rw [z] at k
    have sc:=M.section_zero_sum f
    have dis (z:C):f z=bitStat 0 oddHeight z+bitStat 1 oddHeight z:=by
      rw [h]
      unfold bitStat
      rcases Binary60.Low.bitCases (halfBit z.val) with j|j <;> simp [j]
    have lift (p:F):
        M.sectionSum p (nonzeroStat f)=M.sectionSum p (nonzeroStat (bitStat 0 oddHeight))+
          M.sectionSum p (nonzeroStat (bitStat 1 oddHeight)):=by
      unfold sectionSum
      simp only [←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun r _=>?_)))
      unfold nonzeroStat
      split <;> simp [dis]
    change M.sectionSum 0 (nonzeroStat f)+M.sectionSum 1 (nonzeroStat f)=_ at sc
    rw [lift,lift,os,op,Os,Op] at sc
    have v:=per p
    omega
  let B:ℕ:=(Binary60.lines C Finset.univ).toNat
  have hB:(B:ℤ)=Binary60.lines C Finset.univ:=Int.toNat_of_nonneg (by omega)
  refine ⟨capE,?_⟩
  apply make_distribution period S.d E x a B nA h0 h1 h2 h3 hE.symm t0 t1 o total oddmass gap f4 square
  · rw [hB]
    exact hit
  · omega
  · intro e
    have b:=h25 e
    omega

end Binary57.Chart.OneProjection
