int f(bool b);

int f(bool b)
{
    int *p = nullptr;
    if (b) {
        int x = 1;
        p = &x;
        goto CLEANUP;
    }
    p = nullptr;
CLEANUP:
    {
        return p == nullptr ? 0 : *p; // error: p may point to freed memory where it's dereferenced
    }
}
