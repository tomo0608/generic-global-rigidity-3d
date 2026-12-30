import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPowerTest
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordShift
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordWalk

/-! Recover a nonzero matrix entry from a retained word. A test with
one fewer variable class finds a nonzero coefficient. The shift then
turns that coefficient into an entry of the original power. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {d : Fin 3 → ℕ}

theorem System.walks_entry [Fintype β] [DecidableEq β]
    (S : System ι ι α) (k : Fin 3) (words : β → List α) (M : Point α d)
    (t : ℕ) (a b : ι) (r : β) (u v : Block.TensorIndex d) :
    ((S.walks k words).eval M ^ t) (walkStart words a r,u) (⟨r,b,0⟩,v) =
      S.word k M t (words r) (a,u) (b,v) := by
  change (((S.walks k words).eval M ^ t).submatrix (walkEquiv ι words d) (walkEquiv ι words d))
    ⟨r,(a,u),Fin.last _⟩ ⟨r,(b,v),0⟩ = _
  rw [S.walks_power_blocks,blockDiagonal'_apply_eq,WordShift.walk_pow]
  simp [System.word]

namespace PowerTest
variable (p : PowerTest) (S : System ι ι α) (k : Fin 3) (t : ℕ) (a b : ι)

/-- Test just the coefficient indexed by w. -/
def queryWord (w : List α) : Input α :=
  let words := fun _ : Unit => w
  p (S.walks k words) t (walkStart words a ()) ⟨(),b,0⟩

def fromWord (w : List α) : Input α :=
  let y := p.queryWord S k t a b w
  ⟨y.sizes * wordFactor k w,wordShift k y.data w⟩

theorem fromWord_hit (w : List α) {J : Finset (Fin 3)}
    (ok : p.Solves (J.erase k)) (supp : S.Supported J)
    {x : Input α} {u v : Block.TensorIndex x.sizes}
    (nz : S.word k x.data t w (a,u) (b,v) ≠ 0) :
    S.PowerHit t a b (p.fromWord S k t a b w) := by
  let words := fun _ : Unit => w
  let y := p.queryWord S k t a b w
  have hit : (S.walks k words).PowerHit t (walkStart words a ()) ⟨(),b,0⟩ y :=
    ok _ _ _ _ (S.walks_supported k words supp)
      ⟨x,u,v,(S.walks_entry k words x.data t a b () u v).trans_ne nz⟩
  obtain ⟨u',v',e⟩ := hit
  have z : S.word k y.data t w (a,u') (b,v') ≠ 0 :=
    (S.walks_entry k words y.data t a b () u' v').symm.trans_ne e
  exact word_shift_nonzero S k y.data t w a b u' v' z

def findWord (W : Finset (List α)) : Input α :=
  firstGood W.toList (p.fromWord S k t a b) (fun _ => S.PowerHit t a b) (zeroPoint α)

theorem findWord_hit (W : Finset (List α)) {J : Finset (Fin 3)}
    (ok : p.Solves (J.erase k)) (supp : S.Supported J)
    {x : Input α} {u v : Block.TensorIndex x.sizes} {w : List α} (hw : w ∈ W)
    (nz : S.word k x.data t w (a,u) (b,v) ≠ 0) :
    S.PowerHit t a b (p.findWord S k t a b W) := by
  obtain ⟨_,h⟩ := firstGood_spec W.toList (p.fromWord S k t a b)
    (fun _ => S.PowerHit t a b) (zeroPoint α) w (mem_toList.mpr hw)
    (p.fromWord_hit S k t a b w ok supp nz)
  exact h

end PowerTest
end Rigidity.E3.PC
