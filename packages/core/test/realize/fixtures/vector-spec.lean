namespace VectorFixture

def evaluateVector (input expected : String) : Bool :=
  input == expected && (input == "{\"amount\":1}" || input == "{\"amount\":2}")

theorem evaluateVector_accepts_canonical_one :
    evaluateVector "{\"amount\":1}" "{\"amount\":1}" = true := by
  decide

end VectorFixture
