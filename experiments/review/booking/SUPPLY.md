# Replace the provider

Read `RULES.md`, `client.lor` and `interface.txt`. Another supplier
has left the public contract. Provide your own `swap.lorlib` implementing
the same business rules within the contract. Keep the client and
interface unchanged. Your guest has one Wasm page.

Before running `./lorenz` for the first time, save a copy as
`first/swap.lorlib`. Leave it unchanged. You may then check and revise
`swap.lorlib` at the download root. The previous implementation is
unavailable to you. To test, you can copy your own implementation to
`bins.lorlib` locally. We will try the replacement with the original
provider and unchanged client. Leave a short `NOTE.md` describing
what you checked and any assumptions.
