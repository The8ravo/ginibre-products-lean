import GinibreProducts.Ribbon.PositiveTracePlanCoding

/-!
# Realizing every finite graph decoration by an actual positive plan

The outer colors, signs, direct words, and end records impose no extra
existence condition. Each exterior edge can use one block with upper
color K. Decoding these literal edge words gives a genuine plan with
exactly the prescribed colors and individually derived outward signs.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePlanCoding
noncomputable section

open Decorations

/-- One genuine block exists between any two terminal lower colors. -/
def oneBlockMiddle {K : ℕ} (i j : Fin K) : LiteralMiddleChain K i j where
  turns := 0
  inside := Fin.elim0
  upper t := ⟨⟨K, Nat.lt_succ_self K⟩,
    (literalMiddleLower i j Fin.elim0 t.castSucc).isLt,
    (literalMiddleLower i j Fin.elim0 t.succ).isLt⟩

/-- A direct edge has its unique empty middle; an exterior edge has one block. -/
def defaultMiddleChoice {K : ℕ} (x y : Fin (K + 1)) (a b : Bool) :
    (mode : Bool) → (d : MixedEdgeData K x y a b mode) → MiddleChoice x y a b mode d
  | true, _ => PUnit.unit
  | false, d => oneBlockMiddle
      (endChainTerminalFin (Nat.le_of_lt_succ x.isLt) d.1.val)
      (endChainTerminalFin (Nat.le_of_lt_succ y.isLt) d.2.val)

variable {Dart : Type} (P : VertexPresentation.Data Dart) (K : ℕ)

def defaultMiddleChoices (mode : P.Pair → Bool) (δ : MixedGraphDecoration P K mode) :
    MiddleChoices P K mode δ :=
  fun e => defaultMiddleChoice
    (mixedGraphEndpointColor P δ.1 e false) (mixedGraphEndpointColor P δ.1 e true)
    (δ.2.1 (P.pairEndpoint e false)) (δ.2.1 (P.pairEndpoint e true)) (mode e) (δ.2.2 e)

/-- The independent outer graph decoration is realized by actual positive words. -/
def planFromDecoration (mode : P.Pair → Bool) (δ : MixedGraphDecoration P K mode) :
    EdgeSubdivisionColors.Plan P K :=
  (planCodingEquiv P K).symm ⟨mode, δ, defaultMiddleChoices P K mode δ⟩

theorem planFromDecoration_colors (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) :
    (planFromDecoration P K mode δ).colors = δ.1 :=
  planCodingEquiv_decode_colors P K ⟨mode, δ, defaultMiddleChoices P K mode δ⟩

theorem planFromDecoration_sign (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) :
    (planFromDecoration P K mode δ).outwardSign = δ.2.1 :=
  planCodingEquiv_decode_sign P K ⟨mode, δ, defaultMiddleChoices P K mode δ⟩

end
end GinibreProducts.Ribbon.PositiveTracePlanCoding
