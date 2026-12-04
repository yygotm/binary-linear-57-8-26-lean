import Binary57.NineOnePlane
import Binary57.FourWalshCount
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {C:BinaryCode 57} (D:Chart C 6 2)

structure OneProjection where
  G:D.GoodPoint
  e:(Word 2×Word 4)≃ₗ[F] Word 6
  image:e (xy,0)=G.z
  only:nonsing C={G.p}
  form:∀ p w,D.qBase (e (p,w))=anis p+hyp4 w
  parity:∀ (p:Word 2) (w:Word 4),p=0 ∨ p=xy →
       ∀ r:Word 2,heightParity (D.word (e (p,w)) r).val=spike4 w

namespace OneProjection
variable {D} (M:OneProjection D)

noncomputable def outsideMarks := (D.group 0).filter (fun i=>D.phase i M.G.z=1)
noncomputable def P (i:Fin 57):Word 2×Word 4:=M.e.symm (D.frequency i)
noncomputable def bucket (w:Word 4):ℕ:=(M.outsideMarks.filter (fun i=>(M.P i).2=w)).card

theorem bill (i:Fin 57) (mi:i∈D.group 0) (hr:Module.finrank F (radical C)=2)
    (ev:∀ x:C,2∣wt x.val) (x:Word 2×Word 4):
    D.phase i (M.e x)=qPair (M.P i).1 x.1+wPair (M.P i).2 x.2 := by
  have m:marked C i:=(Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ mi)).2
  rw [D.phase_frequency i m,←M.e.apply_symm_apply (D.frequency i)]
  exact D.anis_split_pair ev M.e M.form _ _ _ _

theorem bin_total : (∑ w:Word 4,M.bucket w)=M.outsideMarks.card:=by
  unfold bucket
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem bin_omega (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) :
    ∀ i∈M.outsideMarks,hyp4 (M.P i).2=1 := by
  intro i mi
  obtain ⟨im,one⟩:=Finset.mem_filter.mp mi
  have f:=M.bill i im hr ev (xy,0)
  rw [M.image,one,show wPair (M.P i).2 0=0 from (by decide : ∀ w:Word 4,wPair w 0=0) _,add_zero] at f
  have eq:=D.phase_frequency i ((Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ im)).2) M.G.z
  have notG:i≠M.G.p:=by
    intro e
    rw [e] at one eq
    have mark : marked C M.G.p := (Finset.mem_filter.mp (show M.G.p∈selected C from (marked_group D hr).symm ▸ (e ▸ im))).2
    have a:D.quotientPair M.G.z M.G.z=0:=Symplectic.alternating ev (D.word M.G.z 0)
    rw [D.frequency_good hr M.G mark,a] at eq
    exact one_ne_zero (one.symm.trans eq)
  have mark:halfBit (rep C i).val=0:=by
    rcases Binary60.Low.bitCases (halfBit (rep C i).val) with q|q
    · exact q
    · have h:i∈nonsing C:=Finset.mem_filter.mpr ⟨(marked_group D hr).symm ▸ im,q⟩
      rw [M.only,Finset.mem_singleton] at h
      exact (notG h).elim
  have e:=D.q_descends hk ev (by omega) (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2
  rw [show D.word (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2=rep C i from D.coords.apply_symm_apply _,mark] at e
  have q:D.qBase (M.e (M.P i))=0:=by rw [P,M.e.apply_symm_apply]; exact e.symm
  change D.qBase (M.e ((M.P i).1,(M.P i).2))=0 at q
  rw [M.form,(by decide : ∀ p:Word 2,1=qPair p xy→anis p=1) _ f] at q
  exact (by decide : ∀ a:F,1+a=0→a=1) _ q

theorem bin_at_most_two (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2) (w:Word 4) :
    M.bucket w≤2 := by
  let s := M.outsideMarks.filter (fun i=>(M.P i).2=w)
  let image := Finset.univ.filter (fun p:Word 2=>qPair p xy=1)
  change s.card≤2
  have c:image.card=2:=by decide
  rw [←c]
  apply Finset.card_le_card_of_injOn (fun i=>(M.P i).1)
  · intro i mi
    have io: i∈M.outsideMarks:=(Finset.mem_filter.mp mi).1
    obtain ⟨ig,b⟩:=Finset.mem_filter.mp io
    have e:=M.bill i ig hr ev (xy,0)
    rw [M.image,b,show wPair (M.P i).2 0=0 from (by decide : ∀ w:Word 4,wPair w 0=0) _,add_zero] at e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩
  · intro i mi j mj eq
    have I:=Finset.mem_filter.mp ((Finset.mem_filter.mp mi).1)
    have J:=Finset.mem_filter.mp ((Finset.mem_filter.mp mj).1)
    have mark (i:Fin 57) (q:i∈D.group 0):marked C i:=
      (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ q)).2
    apply D.frequency_inj hi i j (mark _ I.1) (mark _ J.1)
    have p:M.P i=M.P j:=Prod.ext eq ((Finset.mem_filter.mp mi).2.trans (Finset.mem_filter.mp mj).2.symm)
    exact M.e.symm.injective p

theorem bin_sign (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2):
    (∑ y:Word 4,(M.bucket y:ℤ)*sign (hyp4 y))= -(M.outsideMarks.card:ℤ) := by
  have row (y:Word 4): (M.bucket y:ℤ)*sign (hyp4 y)= -(M.bucket y:ℤ):=by
    by_cases q:hyp4 y=1
    · rw [q,show sign (1:F)= -1 by decide]; ring
    · have e:(M.outsideMarks.filter (fun i=>(M.P i).2=y))=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i mi
        obtain ⟨m,h⟩:=Finset.mem_filter.mp mi
        exact q (h ▸ M.bin_omega hk ev br hr i m)
      simp [bucket,e]
  simp only [row,Finset.sum_neg_distrib,←Nat.cast_sum,M.bin_total]

theorem bin_char (y:Word 4) :
    transform4 (fun w=>(M.bucket w:ℤ)) y=∑ i∈M.outsideMarks,sign (wPair (M.P i).2 y) := by
  simp only [transform4,bucket,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>by simp [Finset.sum_ite_eq',Finset.mem_univ])

end OneProjection
end Binary57.Chart
