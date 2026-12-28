# The Procedure foo without the Contract of print

**Negative test:** [`foo.qda.md`](../foo.qda.md) without the contract (2) of
`print`: `print` is unknown code, so it need not return, and (1) is not
proved. (3) does not need (2) as an assumption.

```qda
program "../foo.repeat";

assert fooPost:
  &tar == foo -> <#>(num == 4);
```
