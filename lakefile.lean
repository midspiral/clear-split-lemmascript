import Lake
open Lake DSL System

require velvet from ".." / "velvet"
require LemmaScript from ".." / "LemmaScript"

package ClearSplitLemmaScript where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

@[default_target]
lean_lib Logic where
  srcDir := "src/logic"
  roots := #[`«logic.types», `«logic.def», `«logic.proof»]
