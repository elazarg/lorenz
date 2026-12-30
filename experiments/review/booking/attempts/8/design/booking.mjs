export function quote(binsWords, holdsWords) {
  if (binsWords > 9600 || holdsWords > 128) return null
  // Admission precedes shape validation, so only complete triples count.
  const bins = Math.floor(binsWords / 3)
  const pass = 11 * bins * holdsWords + 68 * bins + 24 * holdsWords + 64
  return [pass + 4, binsWords + holdsWords + 2 * bins, 1]
}
