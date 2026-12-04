import Binary57.PentagonSyndrome
import Binary57.PentagonMass
import Binary57.FiveSevenFrequencies
namespace Binary57.PentagonModel
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

theorem half_parity_sum (x:Word 6):
    (D.halfMass (M.coord x) r01:F)+(D.halfMass (M.coord x) r10:F)+
    (D.halfMass (M.coord x) r11:F)=0 := by
  unfold halfMass
  simp only [sum_four,show dot r01 0=0 by decide,show dot r01 r01=1 by decide,
    show dot r01 r10=0 by decide,show dot r01 r11=1 by decide,show dot r10 0=0 by decide,
    show dot r10 r01=0 by decide,show dot r10 r10=1 by decide,show dot r10 r11=1 by decide,
    show dot r11 0=0 by decide,show dot r11 r01=1 by decide,show dot r11 r10=1 by decide,
    show dot r11 r11=0 by decide,zero_ne_one,ite_false,ite_true,zero_add,add_zero,Int.cast_add]
  exact (by decide : ∀ a b c:F,(a+c)+(b+c)+(a+b)=0) _ _ _

theorem four_extra (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (cap:∀ x,v x=4→∀ u,D.ht (M.coord x) u≤3)
    (x:Word 6) (four:v x=4) (a b c:Word 2)
    (rot:(a=r01 ∧ b=r10 ∧ c=r11) ∨ (a=r10 ∧ b=r11 ∧ c=r01) ∨ (a=r11 ∧ b=r01 ∧ c=r10))
    (decompA:L M a x=4*fourExtra M a x) (decompB:L M b x=4*fourExtra M b x)
    (decompC:L M c x=4*fourExtra M c x) :
    2≤fourExtra M a x+fourExtra M b x+fourExtra M c x := by
  have nx:x≠0:=fun e=>by rw [e,origin] at four; omega
  have low:=D.capped_joint_loss hd ev (M.coord.map_ne_zero_iff.mpr nx) ((M.off x nx).trans four) (cap x four)
  have eq (d:Word 2):L M d x=D.loss (M.coord x) d:=if_neg nx
  have t : 6≤L M a x+L M b x+L M c x := by
    simp only [eq]
    rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  rw [decompA,decompB,decompC] at t
  omega

include M in
theorem no_pentagon_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (cap:∀ x,v x=4→∀ u,D.ht (M.coord x) u≤3)
    (org:D.layerMass 0= -2)
    (profile : [(D.group (dotHom r01)).card,(D.group (dotHom r10)).card,(D.group (dotHom r11)).card].Perm [20,16,16]) : False := by
  let n (a:Word 2) := (D.group (dotHom a)).card
  have splits : (n r01=20 ∧ n r10=16 ∧ n r11=16) ∨
      (n r10=20 ∧ n r11=16 ∧ n r01=16) ∨
      (n r11=20 ∧ n r01=16 ∧ n r10=16) := by
    have mem (a:ℕ) (ma:a∈[n r01,n r10,n r11]):a=20 ∨ a=16 := by
      simpa using profile.mem_iff.mp ma
    have a:=mem (n r01) (by simp)
    have b:=mem (n r10) (by simp)
    have c:=mem (n r11) (by simp)
    have t:=profile.sum_eq
    simp only [List.sum_cons,List.sum_nil,add_zero] at t
    change n r01+(n r10+n r11)=52 at t
    omega
  obtain ⟨a,b,c,ha,hb,hc,rot⟩ :
      ∃ a b c:Word 2,n a=20 ∧ n b=16 ∧ n c=16 ∧
      ((a=r01 ∧ b=r10 ∧ c=r11) ∨ (a=r10 ∧ b=r11 ∧ c=r01) ∨ (a=r11 ∧ b=r01 ∧ c=r10)) := by
    rcases splits with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨r01,r10,r11,a,b,c,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨r10,r11,r01,a,b,c,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨r11,r01,r10,a,b,c,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  have nz : a≠0 ∧ b≠0 ∧ c≠0 := by
    rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨u,ua,uo,ud⟩:=loss_model M hk hd ev hi ub a nz.1
  obtain ⟨s,sb,so,sd⟩:=loss_model M hk hd ev hi ub b nz.2.1
  obtain ⟨t,tc,tOrigin,td⟩:=loss_model M hk hd ev hi ub c nz.2.2
  obtain ⟨uz,ue,ubgt⟩:=group20 M hk ev hi ub org a nz.1 ha u uo ud
  obtain ⟨sr,sf,se,sbgt⟩:=group16 M hk ev hi ub org b nz.2.1 hb s so sd
  obtain ⟨tr,tf,te,tbgt⟩:=group16 M hk ev hi ub org c nz.2.2 hc t tOrigin td
  have same (x:Word 6) (hx:v x=2 ∨ v x=4):scalar s x=scalar t x := by
    have p:(D.halfMass (M.coord x) a:F)+(D.halfMass (M.coord x) b:F)+
        (D.halfMass (M.coord x) c:F)=0:=by
      have e:=half_parity_sum M x
      rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact e
      · rw [show (D.halfMass (M.coord x) r10:F)+(D.halfMass (M.coord x) r11:F)+ (D.halfMass (M.coord x) r01:F)=(D.halfMass (M.coord x) r01:F)+(D.halfMass (M.coord x) r10:F)+(D.halfMass (M.coord x) r11:F) by abel]
        exact e
      · rw [show (D.halfMass (M.coord x) r11:F)+(D.halfMass (M.coord x) r01:F)+ (D.halfMass (M.coord x) r10:F)=(D.halfMass (M.coord x) r01:F)+(D.halfMass (M.coord x) r10:F)+(D.halfMass (M.coord x) r11:F) by abel]
        exact e
    rw [ua x hx,sb x hx,tc x hx,uz x,zero_add] at p
    exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ p
  have costs:cost s=cost t:=by
    unfold cost; apply Finset.sum_congr rfl; intro x mx
    unfold base; split
    · rename_i hx; rw [same x hx]
    · rfl
  have lower (x:Word 6) (mx:x∈fourZero s) :
      2 ≤ fourExtra M a x+fourExtra M b x+fourExtra M c x := by
    obtain ⟨_,vx,z⟩:=Finset.mem_filter.mp mx
    have tz:scalar t x=0:=(same x (Or.inr vx)).symm.trans z
    have local_loss (k:Word 2) (d:Word 5) (e:scalar d x=0)
        (eq:L M k x=base d x+2*extra M k x+4*fourExtra M k x) :
        L M k x=4*fourExtra M k x := by
      simpa [base,extra,vx,e] using eq
    exact four_extra M hd ev cap x vx a b c rot
      (local_loss a u (uz x) (ud x)) (local_loss b s z (sd x)) (local_loss c t tz (td x))
  have lb : 6≤H M a+H M b+H M c := by
    have h0 := Finset.sum_le_sum (s:=fourZero s) (fun x xmem=>lower x xmem)
    have ss:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x=>
      fourExtra M a x+fourExtra M b x+fourExtra M c x) (Finset.subset_univ (fourZero s))
      (fun x _ _=>by unfold fourExtra; split <;> split <;> split <;> omega)
    rw [Finset.sum_const,nsmul_eq_mul] at h0
    simp only [Finset.sum_add_distrib] at h0
    simp only [Finset.sum_add_distrib] at ss
    change _≤H M a+H M b+H M c at ss
    omega
  have en1:0≤E M a:=(nonneg M a).1
  have en2:0≤E M b:=(nonneg M b).1
  have en3:0≤E M c:=(nonneg M c).1
  rcases sr with h|h
  · have z:=se h
    have y:=te (costs.symm.trans h)
    omega
  · omega
end Binary57.PentagonModel
