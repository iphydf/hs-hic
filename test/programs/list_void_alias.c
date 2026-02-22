typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_clear(Table *_Nonnull table)
{
    while (table->head != nullptr) {
        Entry *entry = table->head;
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

typedef struct Holder {
    void *_Nullable any;
} Holder;

void f(Table *_Nonnull t, Holder *_Nonnull h) // error: h->any may point to freed memory when f returns
{
    Entry *e = t->head;
    if (e != nullptr) {
        h->any = e;
        t->head = e->next;
        free(e->data);
        free(e);
    }
}
