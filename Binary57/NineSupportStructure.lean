import Binary57.FiveEllipticDescent
import Binary57.MarkSum
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp mem_supp)
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def goodSupport : Finset (Word 6) := supp (fun y=>heightParity (D.word y 0).val)
noncomputable def nsSites : Finset (Word 6) := (nonsing C).image D.frequency

theorem nsSites_card (hi:Function.Injective (column C)) : D.nsSites.card=(nonsing C).card := by
  apply Finset.card_image_of_injOn
  intro i mi j mj eq
  exact D.frequency_inj hi i j (Finset.mem_filter.mp (Finset.mem_filter.mp mi).1).2
    (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2 eq

theorem nsSites_structure (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (top:∀ x:C,wt x.val≤44) :
    D.nsSites⊆D.goodSupport ∧
    (∀ z∈D.nsSites,D.qBase z=1) ∧
    (∀ z∈D.nsSites,∀ t∈D.nsSites,z≠t→D.quotientPair z t=1) ∧
    (∀ y∈D.goodSupport,y≠0→y∉D.nsSites→∀ z∈D.nsSites,D.quotientPair z y=1) := by
  have along (z:Word 6) (mz:z∈D.nsSites):∃ G:GoodPoint D,G.p∈nonsing C ∧ G.z=z := by
    obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp mz
    obtain ⟨G,e⟩:=D.goodPoint_at hk hd ev hf hi top (by omega) _ mi
    have mg:G.p∈nonsing C:=e ▸ mi
    have mp:marked C G.p:=(Finset.mem_filter.mp (Finset.mem_filter.mp mg).1).2
    exact ⟨G,mg,(D.frequency_good hr G mp).symm.trans (congrArg D.frequency e)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z mz
    obtain ⟨G,_,rfl⟩:=along z mz
    have go:=G.full_shortened hk hd ev (by omega) (Or.inr m) G.z 0 (Symplectic.alternating ev (D.word G.z 0))
    rw [if_pos (Or.inr rfl)] at go
    exact mem_supp.mpr (fun e=>zero_ne_one (e.symm.trans go))
  · intro z mz
    obtain ⟨G,_,rfl⟩:=along z mz
    exact G.one
  · intro z mz t mt ne
    obtain ⟨G,mg,rfl⟩:=along z mz
    obtain ⟨J,mj,rfl⟩:=along t mt
    apply G.distinct_pair hk hd ev hi (by omega) (Or.inr m) J
    have ng:G.z=D.frequency G.p:=(D.frequency_good hr G (Finset.mem_filter.mp (Finset.mem_filter.mp mg).1).2).symm
    have nj:J.z=D.frequency J.p:=(D.frequency_good hr J (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2).symm
    rw [ng,nj] at ne
    exact fun eq=>ne (congrArg D.frequency eq)
  · intro y my zero ns z mz
    obtain ⟨G,_,rfl⟩:=along z mz
    apply (Binary60.Low.bitCases _).resolve_left
    intro p
    have eq:=G.full_shortened hk hd ev (by omega) (Or.inr m) y 0 p
    have ne:y≠G.z:=fun u=>ns (u.symm ▸ mz)
    rw [if_neg (not_or.mpr ⟨zero,ne⟩)] at eq
    exact (mem_supp.mp my) eq
end Binary57.Chart
