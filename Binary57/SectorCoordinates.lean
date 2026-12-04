import Binary57.FrameSectors
import Binary57.EdgeColorModel
namespace Binary57.Marks.StarFrame.Axes
open Binary58 BinaryBasics CodeArithmetic Symplectic EdgeColor
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
variable {C:BinaryCode 57} {A:StarFrame C} (J:Axes A)
def half (b:Bool) (x:Word 4):Word 2:=if b then ![x 0,x 1] else ![x 2,x 3]
def extend (b:Bool) (y:Word 2):Word 4:=if b then ![y 0,y 1,0,0] else ![0,0,y 0,y 1]
def state (b:Bool) (c:C):State:=(A.projection c,half b (J.t c))
private theorem recovers:∀ b:Bool,∀ x:Word 4,axis b x → extend b (half b x)=x:=by decide +kernel
private theorem q_half:∀ b:Bool,∀ x:Word 4,axis b x → anisPair x=if half b x=0 then 0 else 1:=by decide +kernel
private theorem pair_half:∀ b:Bool,∀ x y:Word 4,axis b y →
    stdPair 2 0 x y=half b x 0*half b y 1+half b x 1*half b y 0:=by decide +kernel
private theorem axes_orth:∀ b:Bool,∀ x y:Word 4,axis (!b) x → axis b y → stdPair 2 0 x y=0:=by decide +kernel

theorem sector_inj (b:Bool) {c d:C} (cc:axis b (J.t c)) (dd:axis b (J.t d)) (e:J.state b c=J.state b d):c=d:=by
  change (A.projection c,half b (J.t c))=(A.projection d,half b (J.t d)) at e
  have xx:A.projection c=A.projection d:=(Prod.mk.inj e).1
  have z:half b (J.t c)=half b (J.t d):=(Prod.mk.inj e).2
  have yy:J.t c=J.t d:=(recovers b _ cc).symm.trans ((congrArg (extend b) z).trans (recovers b _ dd))
  calc c=A.U (A.projection c)+(J.e (J.t c)).val:=(J.recover c).symm
       _=A.U (A.projection d)+(J.e (J.t d)).val:=by rw [xx,yy]
       _=d:=J.recover d

theorem sector_q (ev:∀ x:C,2∣wt x.val) (b:Bool) (c:C) (g:GoodWord c) (cc:axis b (J.t c)):EdgeColor.chi (J.state b c)=1:=by
  have q:=J.good_q ev c g; rw [q_half b _ cc] at q; exact q
theorem sector_pair (ev:∀ x:C,2∣wt x.val) (b:Bool) (c d:C) (dd:axis b (J.t d)):
    dot c.val d.val=bil (J.state b c) (J.state b d):=by
  rw [J.full_pair ev,pair_half b _ _ dd]; rfl
theorem opposite_perp (ev:∀ x:C,2∣wt x.val) (b:Bool) (c d:C) (pc:A.projection c=0)
    (cc:axis (!b) (J.t c)) (dd:axis b (J.t d)):dot c.val d.val=0:=by
  rw [J.full_pair ev,pc,axes_orth b _ _ cc dd,add_zero]
  exact (by decide : ∀ x:Word 4,modelPair 0 x=0) _

 
theorem opposite_count (ev:∀ x:C,2∣wt x.val) (b:Bool) (S:Finset C)
    (all:∀ c∈S,A.projection c=0 ∧ axis (!b) (J.t c) ∧ GoodWord c):S.card≤3:=by
  let f (x:C):Word 2:=half (!b) (J.t x)
  have inj:Set.InjOn f (S:Set C):=by
    intro x mx y my eq; have a:=all x mx; have d:=all y my
    apply J.sector_inj (!b) a.2.1 d.2.1; exact Prod.ext (a.1.trans d.1.symm) eq
  have nz (c:C) (mc:c∈S):f c≠0:=by
    intro z; obtain ⟨p,t,g⟩:=all c mc
    have q:=J.sector_q ev (!b) c g t
    change Q4 (A.projection c)+(if f c=0 then 0 else 1)=1 at q
    rw [p,if_pos z] at q; exact (by decide : ¬(Q4 0+(0:F)=1)) q
  have sub:S.image f⊆Finset.univ.erase (0:Word 2):=by
    intro y my; obtain ⟨x,m,rfl⟩:=Finset.mem_image.mp my; exact Finset.mem_erase.mpr ⟨nz x m,Finset.mem_univ _⟩
  have cap:=Finset.card_le_card sub; rw [Finset.card_image_of_injOn inj] at cap
  exact cap.trans (by decide)
end Binary57.Marks.StarFrame.Axes
