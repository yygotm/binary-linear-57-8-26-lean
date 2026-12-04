import Binary57.OddLabelCounts
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1550000

def labelBit (s t:F):Fin 4 :=
  ⟨s.val+2*t.val,by have y:=s.val_lt; have z:=t.val_lt; omega⟩

def imageCounts {I:Type*} (S:Finset I) (f:I→Fin 4):LabelCounts :=
  ⟨(S.filter (fun i=>f i=1)).card,(S.filter (fun i=>f i=2)).card,
    (S.filter (fun i=>f i=3)).card⟩

theorem label_total {I:Type*} (S:Finset I) (f:I→Fin 4):
    (imageCounts S f).total≤S.card := by
  have h (w:Fin 4) :
      (if w=1 then 1 else 0)+(if w=2 then 1 else 0)+(if w=3 then 1 else 0)≤1:=by
    revert w
    decide
  unfold imageCounts LabelCounts.total
  simp only [Finset.card_filter,←Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _=>h (f i))).trans_eq (by simp)

theorem expand_labels {I:Type*} (S:Finset I) (s t:I→F):
    let n:=imageCounts S (fun i=>labelBit (s i) (t i))
    (∑ i∈S,(s i).val)=n.a+n.c ∧
    (∑ i∈S,(t i).val)=n.b+n.c ∧
    (∑ i∈S,(s i*t i).val)=n.c := by
  dsimp only
  have u:∀ a b:F,a.val=(if labelBit a b=1 then 1 else 0)+(if labelBit a b=3 then 1 else 0):=by decide
  have v:∀ a b:F,b.val=(if labelBit a b=2 then 1 else 0)+(if labelBit a b=3 then 1 else 0):=by decide
  have w:∀ a b:F,(a*b).val=(if labelBit a b=3 then 1 else 0):=by decide
  have us (i:I):=u (s i) (t i)
  have vs (i:I):=v (s i) (t i)
  simp only [us,vs,w,Finset.sum_add_distrib,imageCounts,Finset.card_filter,and_self]

theorem balanced_of_parity {I:Type*} (S:Finset I) (s t:I→F)
    (s0:∑ i∈S,s i=0) (t0:∑ i∈S,t i=0):
    (imageCounts S (fun i=>labelBit (s i) (t i))).balanced := by
  obtain ⟨u,v,_⟩:=expand_labels S s t
  let n:=imageCounts S (fun i=>labelBit (s i) (t i))
  have p:(∑ i∈S,((s i).val:F))=0:=by simp [s0]
  have q:(∑ i∈S,((t i).val:F))=0:=by simp [t0]
  rw [←Nat.cast_sum,u] at p
  rw [←Nat.cast_sum,v] at q
  change ((n.a+n.c:ℕ):F)=0 at p
  change ((n.b+n.c:ℕ):F)=0 at q
  have a:2∣n.a+n.c:=(ZMod.natCast_eq_zero_iff _ _).mp p
  have b:2∣n.b+n.c:=(ZMod.natCast_eq_zero_iff _ _).mp q
  unfold LabelCounts.balanced
  change n.a%2=n.b%2 ∧ n.b%2=n.c%2
  omega

theorem imageCounts_partition {I:Type*} (S:Finset I) (f:I→Fin 4) (p:I→Prop) [DecidablePred p] :
    imageCounts S f=(imageCounts (S.filter p) f).combine (imageCounts (S.filter (fun i=>¬p i)) f) := by
  have eq (a:Fin 4):(S.filter (fun i=>f i=a)).card=
      ((S.filter p).filter (fun i=>f i=a)).card+((S.filter (fun i=>¬p i)).filter (fun i=>f i=a)).card:=by
    have yes : (S.filter p).filter (fun i=>f i=a)=(S.filter (fun i=>f i=a)).filter p:=by
      ext i
      simp only [Finset.mem_filter]
      tauto
    have no : (S.filter (fun i=>¬p i)).filter (fun i=>f i=a)=(S.filter (fun i=>f i=a)).filter (fun i=>¬p i):=by
      ext i
      simp only [Finset.mem_filter]
      tauto
    rw [yes,no,Finset.card_filter_add_card_filter_not]
  simp only [imageCounts,LabelCounts.combine,eq]

variable {C:BinaryCode 57}

theorem blocks_parity (w:Word 6):
    (∑ i∈(Finset.univ.filter (fun i:Fin 8=>i.val<3)),blockEmbed w i)=0 ∧
    (∑ i∈(Finset.univ.filter (fun i:Fin 8=>¬i.val<3)),blockEmbed w i)=0 := by
  revert w
  decide +kernel

theorem odd_label_pattern (u v:Word 6) (u0:u≠0) (v0:v≠0) (uv:u≠v)
    (ort:bPair u v=0) (non:bForm u=1 ∨ bForm v=1) :
    let I:=Finset.univ.filter (fun i:Fin 8=>i.val<3)
    let J:=Finset.univ.filter (fun i:Fin 8=>¬i.val<3)
    let lab (i:Fin 8):=labelBit (blockEmbed u i) (blockEmbed v i)
    ∃ p:Fin 6,((imageCounts I lab).switch p,(imageCounts J lab).switch p)∈oddPatterns := by
  dsimp only
  let s:=blockEmbed u
  let t:=blockEmbed v
  let f (i:Fin 8):=labelBit (s i) (t i)
  let S:=Finset.univ.filter (fun i:Fin 8=>i.val<3)
  let U:=Finset.univ.filter (fun i:Fin 8=>¬i.val<3)
  let n:=imageCounts S f
  let m:=imageCounts U f
  let all:=imageCounts Finset.univ f
  have h : all=n.combine m:=imageCounts_partition Finset.univ f (fun i:Fin 8=>i.val<3)
  have bb:n.balanced:=balanced_of_parity S s t (blocks_parity u).1 (blocks_parity v).1
  have cb:m.balanced:=balanced_of_parity U s t (blocks_parity u).2 (blocks_parity v).2
  have z3:S.card=3:=by decide
  have z5:U.card=5:=by decide
  have n3:LabelCounts.total n≤3:=(label_total S f).trans_eq z3
  have m5:LabelCounts.total m≤5:=(label_total U f).trans_eq z5
  have balance:all.balanced:=by
    rw [h]
    unfold LabelCounts.balanced at *
    simp only [LabelCounts.combine]
    omega
  obtain ⟨ws,wt',dotc⟩:=expand_labels Finset.univ s t
  change (∑ i,(s i).val)=all.a+all.c at ws
  change (∑ i,(t i).val)=all.b+all.c at wt'
  change (∑ i,(s i*t i).val)=all.c at dotc
  have dc:2∣all.c:=by
    suffices (all.c:F)=0 from (ZMod.natCast_eq_zero_iff _ _).mp this
    rw [←dotc,Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using (show (∑ x, s x*t x)=0 from ort)
  have validOr:(all.a+all.c)/2%2=1 ∨ (all.b+all.c)/2%2=1:=by
    have q (a:Word 8) (hn:halfBit a=1):((∑ i,(a i).val)/2)%2=1:=by
      change (∑ i,(a i).val)/2%2=1
      rw [←norm_eq_sum]
      have x:=congrArg ZMod.val hn
      simpa only [halfBit,ZMod.val_natCast,ZMod.val_one] using x
    rcases non with du|dv
    · have r:=q s du
      exact Or.inl (ws ▸ r)
    · have r:=q t dv
      exact Or.inr (wt' ▸ r)
  have nonzero : 2≤all.occurs := by
    by_contra! bad
    have c1 (r:Fin 4) (i:Fin 8) (h0:f i=r) :
        0<(Finset.univ.filter (fun j:Fin 8=>f j=r)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
    have za:(all.a=0 ∨ all.b=0) ∧ (all.a=0 ∨ all.c=0) ∧ (all.b=0 ∨ all.c=0):=by
      unfold LabelCounts.occurs at bad
      split_ifs at bad <;> omega
    by_cases a0:all.a=0
    · rcases za.2.2 with b0|c0
      · have e:s=t:=funext (fun i=>by
          have h:∀ a b:F,labelBit a b≠1→labelBit a b≠2→a=b:=by decide
          exact h _ _ (fun k=>by have j:=c1 1 i k; change 0<all.a at j; omega)
            (fun k=>by have j:=c1 2 i k; change 0<all.b at j; omega))
        exact uv (blockEmbed_inj e)
      · have e:s=0:=funext (fun i=>by
          have h:∀ a b:F,labelBit a b≠1→labelBit a b≠3→a=0:=by decide
          exact h _ _ (fun k=>by have j:=c1 1 i k; change 0<all.a at j; omega)
            (fun k=>by have j:=c1 3 i k; change 0<all.c at j; omega))
        exact u0 (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
    · have b0:=za.1.resolve_left a0
      have c0:=za.2.1.resolve_left a0
      have e:t=0:=funext (fun i=>by
        have h:∀ a b:F,labelBit a b≠2→labelBit a b≠3→b=0:=by decide
        exact h _ _ (fun k=>by have j:=c1 2 i k; change 0<all.b at j; omega)
          (fun k=>by have j:=c1 3 i k; change 0<all.c at j; omega))
      exact v0 (blockEmbed_inj (e.trans blockEmbed.map_zero.symm))
  have valid:validTotals all:=by
    unfold LabelCounts.balanced at balance
    exact ⟨by omega,by omega,by omega,nonzero,validOr⟩
  exact label_counts n m n3 m5 bb cb (h ▸ valid)

end Binary57.EightOdd
