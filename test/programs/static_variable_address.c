static int32_t g_num = 3;

static void set_num(int32_t *_Nonnull num)
{
    *num = 4;
}

void run_it(void);

void run_it(void)
{
    set_num(&g_num);
}
